module Main where

import BDD
import ATTParser
import Flags
import ASM (asmOverrideHeader, decodeAsmChunks, parseAsmOps)

import Control.Exception (bracket, evaluate)
import Control.Monad (forM_)
import qualified Data.Map.Strict as Map
import Data.List (isInfixOf)
import System.Console.GetOpt
import System.Directory (getTemporaryDirectory, removeFile)
import System.Exit (ExitCode(..))
import System.IO (hClose, hPutStr, openTempFile)
import System.IO.Error (catchIOError)
import System.Process (readProcessWithExitCode)
import Test.Tasty.HUnit (assertFailure)

main :: IO ()
main = specMain $ do
  describe "asm parser" $ do
    -- 64bit
    forM_ [("x86_64 linux", "test/asm/x86_64-linux.s")
          ,("x86_64 macos", "test/asm/x86_64-mac.s")
          ,("x86_64 mingw", "test/asm/x86_64-mingw32.s")
          ,("aarch64 ios",  "test/asm/aarch64-ios.s")
          ,("aarch64 linux","test/asm/aarch64.s")
          ,("sparc64 linux","test/asm/sparc64-linux.s")
          ,("mips64 linux", "test/asm/mips64-linux.s")
          ,("powerpc64 linux","test/asm/powerpc64-linux.s")
          ,("powerpc64le linux","test/asm/powerpc64le-linux.s")
          ,("hppa linux",   "test/asm/hppa-linux.s")
          ,("m68k linux",   "test/asm/m68k-linux.s")
          ,("alpha linux",  "test/asm/alpha-linux.s")
          ,("ia64 linux",   "test/asm/ia64-linux.s")
          ,("nios2 linux",  "test/asm/nios2-linux.s")
          ,("s390 linux",   "test/asm/s390-linux.s")
          ,("s390x linux",  "test/asm/s390x-linux.s")
          ,("sh4 linux",    "test/asm/sh4-linux.s")
          ]
      $ \(d, f) ->do
      describe d $ do
        x <- runIO $ parse f

        it "x should be 1" $ do
          lookupInteger "x" x `shouldBe` (Just 1)
        it "z should be 0xffffffffffffffff" $ do
          lookupInteger "y" x `shouldBe` (Just 0xffffffffffffffff)
        it "z should be -1" $ do
          lookupInteger "z" x `shouldBe` (Just (-1))

        it "t should be \"Hello World\\\"\\n\\0\"" $ do
          lookupString "t" x `shouldBe` (Just "Hello World\" 12345\0")
    -- 32 bit
    forM_ [("arm ios",      "test/asm/arm-ios.s")
          ,("arm linux",    "test/asm/arm.s")
          ,("x86 linux",    "test/asm/x86-linux.s")
          ,("sparc linux",  "test/asm/sparc-linux.s")
          ,("mips linux",   "test/asm/mips-linux.s")
          ,("powerpc linux","test/asm/powerpc-linux.s")
          ]
      $ \(d, f) ->do
      describe d $ do
        x <- runIO $ parse f

        it "x should be 1" $ do
          lookupInteger "x" x `shouldBe` (Just 1)
        it "z should be 0xffffffff" $ do
          lookupInteger "y" x `shouldBe` (Just 0xffffffff)
        it "z should be -1" $ do
          lookupInteger "z" x `shouldBe` (Just (-1))

        it "t should be \"Hello World\\\"\\n\\0\"" $ do
          lookupString "t" x `shouldBe` (Just "Hello World\" 12345\0")

  describe "flags" $ do
    it "are processed in order" $ do
      -- at the moment this test fails (issue #35)
      let (fs, files, errs) = getOpt Permute options
              [ "--cc=gcc", "--cc=clang"
              , "--include=<include1.h>", "--include=<include2.h>"
              , "--template", "template1", "--template=template2"
              ]
      let mode = foldl (\m f -> f m) emptyMode fs

      configModeMaybe mode cmCompiler `shouldBe` Just "clang"
      configModeMaybe mode cmTemplate `shouldBe` Just "template2"
      configMode      mode cFlags     `shouldBe` Just [Include "<include1.h>", Include "<include2.h>"]

      files `shouldBe` []
      errs `shouldBe` []

  describe "cross asm integer lanes" $ do
    -- GCC 14 prints the low lane of 0x80000000 as -2147483648. Widening
    -- that decimal to Word64 before combining it with the high lane yields
    -- 18446744071562067968.
    it "treats a negative low lane as a uint32" $
      printfChunk "%llu" ["INT 0 -2147483648 0"]
        >>= (`shouldBe` Right "2147483648")
    it "does not smear a negative low lane into INT64_MAX" $
      printfChunk "%llu" ["INT 2147483647 -1 0"]
        >>= (`shouldBe` Right "9223372036854775807")
    it "keeps the sign flag for INT64_MIN" $
      printfChunk "%lld" ["INT -2147483648 0 1"]
        >>= (`shouldBe` Right "-9223372036854775808")

  describe "cross asm string records" $ do
    it "rejects a short record" $
      decodeChunk ["CONST_STR", "STR_BEGIN 10", "S8 65 66 67 68 69 70 71 72", "STR_END"]
        `shouldBe` Left "hsc2hs: short string record: expected 10 bytes, got 8"
    it "rejects an oversize marker" $
      decodeChunk ["ERROR string_exceeds_512"]
        `shouldBe` Left "hsc2hs: string_exceeds_512"

    it "keeps the final byte of a 511-byte string" $
      emittedConstStr (replicate 510 'A' ++ "Z")
    it "keeps the final byte of a 512-byte string" $
      emittedConstStr (replicate 511 'A' ++ "Z")
    it "emits only an error marker for a 513-byte string" $ do
      asm <- compileConstStr (replicate 512 'A' ++ "Z")
      ("ERROR string_exceeds_512" `isInfixOf` asm) `shouldBe` True
      ("STR_BEGIN" `isInfixOf` asm) `shouldBe` False
      case decodeAsmChunks (parseAsmOps asm) of
        Left err -> err `shouldBe` "hsc2hs: string_exceeds_512"
        Right _  -> assertFailure "513-byte string decoded"

configMode :: Mode -> (ConfigM Maybe -> a) -> Maybe a
configMode (UseConfig c) f = Just (f c)
configMode _             _ = Nothing

configModeMaybe :: Mode -> (ConfigM Maybe -> Maybe a) -> Maybe a
configModeMaybe (UseConfig c) f = f c
configModeMaybe _             _ = Nothing

asciiRec :: String -> String
asciiRec payload = ".ascii \"@HSC@" ++ payload ++ "\\n\"\n"

decodeChunk :: [String] -> Either String String
decodeChunk ops =
    fmap (Map.findWithDefault "" 0 . snd) $
        decodeAsmChunks $ parseAsmOps $ concat $
            asciiRec "CHUNK_BEGIN 0" : map asciiRec ops ++ [asciiRec "CHUNK_END 0"]

-- Format string, then one integer record, rendered by the cross printf decoder.
printfChunk :: String -> [String] -> IO (Either String String)
printfChunk fmt ints = pure $ decodeChunk $
    ["PRINTF_BEGIN", "STR_BEGIN " ++ show (length fmt), s8 fmt, "STR_END"] ++ ints ++ ["PRINTF_END"]
  where
    s8 s =
        let bytes = map (show . fromEnum) s ++ replicate (8 - length s) "0"
        in unwords ("S8" : bytes)

emittedConstStr :: String -> IO ()
emittedConstStr s = do
    asm <- compileConstStr s
    case decodeAsmChunks (parseAsmOps asm) of
        Left err -> assertFailure err
        Right (_, m) ->
            Map.lookup 0 m `shouldBe` Just ("\"" ++ s ++ "\"")

compileConstStr :: String -> IO String
compileConstStr s = do
    tmp <- getTemporaryDirectory
    bracket (openTempFile tmp "hsc-str-.c") cleanup $ \(cPath, h) -> do
        hPutStr h $ concat
            [ asmOverrideHeader
            , "void probe(void) {\n"
            , "  HSC_CHUNK_BEGIN(0);\n"
            , "  hsc_const_str(\"", s, "\");\n"
            , "  HSC_CHUNK_END(0);\n"
            , "}\n"
            ]
        hClose h
        let sPath = cPath ++ ".s"
        (code, _, err) <- readProcessWithExitCode "cc"
            ["-S", "-O2", "-std=gnu17", cPath, "-o", sPath] ""
        case code of
            ExitFailure n -> assertFailure ("cc exited " ++ show n ++ "\n" ++ err)
            ExitSuccess -> do
                asm <- readFile sPath
                _ <- evaluate (length asm)
                pure asm
  where
    cleanup (cPath, h) = do
        hClose h `catchIOError` \_ -> pure ()
        removeQuiet cPath
        removeQuiet (cPath ++ ".s")
    removeQuiet p = removeFile p `catchIOError` \_ -> pure ()
