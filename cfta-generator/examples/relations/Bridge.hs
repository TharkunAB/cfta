{- | Spike: run the kernel on the derivations that RelGen enumerates. Each
generated term becomes an Expr of the kernel at runtime; the kernel's
checker must give it the generated type, and its evaluator runs it.

For completeness, the program also enumerates every raw Expr up to a size
(the size of its typing derivation, if it has one), keeps the ones that the
kernel accepts, and compares the counts for each size.
-}
module Main (main) where

import Control.Monad (forM_)
import qualified Data.Map.Strict as Map
import qualified Data.Text as Text
import System.CPUTime (getCPUTime)
import System.Environment (getArgs)
import Text.Printf (printf)

import DHCore.Check (Checked (..), SynthDec (..), checkClosed, derivSize, wfDeclsSize)
import DHCore.Eval (StepsTo (..))
import DHCore.Expr (Expr (..))
import DHCore.Run (EvalResult (..), eval)
import DHCore.Type (Ty (..))
import Data.CFTA.Gen.Synthesis.Dependent (Index (..))
import Data.Nat.Dependent (Nat (..))
import RelGen (closedTerms)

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

main :: IO ()
main = do
    [maxSizeText, rawSizeText] <- getArgs
    start <- getCPUTime
    let generated = closedTerms (read maxSizeText)
        outcome outputs = case outputs of
            [e, a] -> case (toExpr e, toTy a) of
                (Just e', Just a') -> case kernel e' of
                    Just (a'', steps)
                        | a'' == a' -> case steps of
                            Just 0 -> "kernel agrees, a value"
                            Just _ -> "kernel agrees, steps to a value"
                            Nothing -> "kernel agrees, out of fuel"
                        | otherwise -> "kernel type differs"
                    Nothing -> "kernel rejects"
                _ -> "no conversion"
            _ -> "bad outputs"
        table = Map.fromListWith (+) [((size, outcome outputs), 1 :: Int) | (size, outputs, _) <- generated]
    forM_ (Map.toList table) $ \((size, result), count) -> printf "size %2d: %7d %s\n" size count result
    middle <- getCPUTime
    printf "%d generated terms, %.2f s of CPU time\n" (length generated) (fromIntegral (middle - start) / 1e12 :: Double)
    let generatedCounts = Map.fromListWith (+) [(size, 1 :: Int) | (size, _, _) <- generated]
    forM_ [1 .. read rawSizeText] $ \size -> do
        let raw = rawExprs !! size
            accepted = length [() | e <- raw, Just _ <- [kernel e]]
        printf
            "size %2d: %8d raw expressions, %6d accepted by the kernel, %6d generated%s\n"
            size
            (length raw)
            accepted
            (Map.findWithDefault 0 size generatedCounts)
            (if accepted == Map.findWithDefault 0 size generatedCounts then "" else "  MISMATCH")
