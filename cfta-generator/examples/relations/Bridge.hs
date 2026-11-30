{- | Run the kernel of dependent-haskell-core on the System F derivations of
"Data.CFTA.Gen.Dependent.Relation" (the relations of "SystemF"). Each term
becomes an Expr of the kernel at runtime. The kernel's checker must give it
the generated type, and its evaluator runs it.

The program does three runs: all the derivations up to a size; every raw
Expr up to a size (the size of its typing derivation, if it has one), to
compare the number that the kernel accepts with the number of derivations;
and uniform samples of a larger size.
-}
module Main (main) where

import Control.Monad (forM_, replicateM)
import qualified Data.Map.Strict as Map
import qualified Data.Text as Text
import System.CPUTime (getCPUTime)
import System.Environment (getArgs)
import System.IO (BufferMode (LineBuffering), hSetBuffering, stdout)
import Test.QuickCheck (generate)
import Text.Printf (printf)

import DHCore.Check (Checked (..), SynthDec (..), checkClosed, derivSize, wfDeclsSize)
import DHCore.Eval (StepsTo (..))
import DHCore.Expr (Expr (..))
import DHCore.Run (EvalResult (..), eval)
import DHCore.Type (Ty (..))
import Data.CFTA.Gen.Dependent.Index (Index (..))
import Data.CFTA.Gen.Dependent.Relation (Derivation (..), countOfSize, countsUpTo, derivationsUpTo, sampleOfSize)
import Data.Nat.Dependent (Nat (..))
import SystemF (equations, nil, relations, zero)

toNat :: Index -> Maybe Nat
toNat (ICon name []) | name == Text.pack "Zero" = Just Zero
toNat (ICon name [n]) | name == Text.pack "Succ" = Succ <$> toNat n
toNat _ = Nothing

toTy :: Index -> Maybe Ty
toTy (ICon name args) = case (Text.unpack name, args) of
    ("TVar", [x]) -> TVar <$> toNat x
    ("TArr", [a, b]) -> TArr <$> toTy a <*> toTy b
    ("TAll", [b]) -> TAll <$> toTy b
    _ -> Nothing
toTy _ = Nothing

toExpr :: Index -> Maybe Expr
toExpr (ICon name args) = case (Text.unpack name, args) of
    ("EVar", [x]) -> EVar <$> toNat x
    ("ELam", [a, e]) -> ELam <$> toTy a <*> toExpr e
    ("EApp", [f, e]) -> EApp <$> toExpr f <*> toExpr e
    ("ETLam", [e]) -> ETLam <$> toExpr e
    ("ETApp", [e, t]) -> ETApp <$> toExpr e <*> toTy t
    _ -> Nothing
toExpr _ = Nothing

traceLength :: StepsTo e e' -> Int
traceLength StepsRefl = 0
traceLength (StepsCons _ ss) = 1 + traceLength ss

-- | The kernel's type of a closed expression, and the number of steps to a value (Nothing: out of fuel).
kernel :: Expr -> Maybe (Ty, Maybe Int)
kernel e = case checkClosed [] e of
    WellFormed w (Typed a d) ->
        wfDeclsSize w `seq` derivSize d `seq` case eval [] w 1000 e d of
            Evaluated _ ss _ dv -> derivSize dv `seq` Just (a, Just (traceLength ss))
            OutOfFuel _ _ dv -> derivSize dv `seq` Just (a, Nothing)
    _ -> Nothing

natOf :: Int -> Nat
natOf 0 = Zero
natOf k = Succ (natOf (k - 1))

-- | The raw types and expressions whose typing derivation would have this size.
rawTys :: [[Ty]]
rawTys = map tys [0 ..]
  where
    tys s =
        [TVar (natOf (s - 2)) | s >= 2]
            <> [TArr a b | k <- [1 .. s - 2], a <- rawTys !! k, b <- rawTys !! (s - 1 - k)]
            <> [TAll b | s >= 2, b <- rawTys !! (s - 1)]

rawExprs :: [[Expr]]
rawExprs = map exprs [0 ..]
  where
    exprs s =
        [EVar (natOf (s - 2)) | s >= 2]
            <> [ELam a e | k <- [1 .. s - 2], a <- rawTys !! k, e <- rawExprs !! (s - 1 - k)]
            <> [EApp f e | k <- [1 .. s - 2], f <- rawExprs !! k, e <- rawExprs !! (s - 1 - k)]
            <> [ETLam e | s >= 2, e <- rawExprs !! (s - 1)]
            <> [ETApp e t | k <- [1 .. s - 2], e <- rawExprs !! k, t <- rawTys !! (s - 1 - k)]

-- | What the kernel says about a derivation of HasType Zero [] e a.
outcome :: Derivation -> String
outcome derivation = case derivationIndices derivation of
    [_, _, e, a] -> case (toExpr e, toTy a) of
        (Just e', Just a') -> case kernel e' of
            Just (a'', steps)
                | a'' == a' -> case steps of
                    Just 0 -> "kernel agrees, a value"
                    Just _ -> "kernel agrees, steps to a value"
                    Nothing -> "kernel agrees, out of fuel"
                | otherwise -> "kernel type differs"
            Nothing -> "kernel rejects"
        _ -> "no conversion"
    _ -> "bad indices"

seconds :: Integer -> Integer -> Double
seconds start end = fromIntegral (end - start) / 1e12

main :: IO ()
main = do
    hSetBuffering stdout LineBuffering
    [maxSizeText, rawSizeText, sampleSizeText, samplesText] <- getArgs
    let maxSize = read maxSizeText
        rawSize = read rawSizeText
        sampleSize = read sampleSizeText
        samples = read samplesText
        root = (Text.pack "HasType", [zero, nil])
    start <- getCPUTime
    let generated = uncurry (derivationsUpTo equations relations) root maxSize
        table = Map.fromListWith (+) [((size, outcome d), 1 :: Int) | (size, ds) <- generated, d <- ds]
    forM_ (Map.toList table) $ \((size, result), count) -> printf "size %2d: %7d %s\n" size count result
    afterAll <- getCPUTime
    printf "all derivations up to %d: %.2f s of CPU time\n" maxSize (seconds start afterAll)
    let generatedCounts = Map.fromList [(size, length ds) | (size, ds) <- generated]
    forM_ [1 .. rawSize] $ \size -> do
        let raw = rawExprs !! size
            accepted = length [() | e <- raw, Just _ <- [kernel e]]
            expected = Map.findWithDefault 0 size generatedCounts
        printf
            "size %2d: %8d raw expressions, %6d accepted by the kernel, %6d derivations%s\n"
            size
            (length raw)
            accepted
            expected
            (if accepted == expected then "" else "  MISMATCH" :: String)
    let counts = uncurry (countsUpTo equations relations) root sampleSize
    beforeSamples <- getCPUTime
    case sampleOfSize counts sampleSize of
        Nothing -> printf "size %d: no derivation\n" sampleSize
        Just gen -> do
            drawn <- replicateM samples (generate gen)
            let sampled = Map.fromListWith (+) [(outcome d, 1 :: Int) | d <- drawn]
            forM_ (Map.toList sampled) $ \(result, count) -> printf "sample of size %d: %5d %s\n" sampleSize count result
            afterSamples <- getCPUTime
            printf
                "%d samples of size %d among %d derivations: %.2f s of CPU time\n"
                samples
                sampleSize
                (countOfSize counts sampleSize)
                (seconds beforeSamples afterSamples)
