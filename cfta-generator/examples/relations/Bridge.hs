{- | Run the kernel of dependent-haskell-core on the derivations of its typing
relations. The first argument is a file with the rules and the equations of
DHCore.Typing, as Data.CFTA.GHC.Relations writes them, and "Kernel" adds
their modes. Each term becomes an Expr of the kernel at runtime. The kernel's checker
must give it the generated type, and its evaluator runs it.

With the empty signature, the program runs all the derivations up to a
size, and every raw Expr up to a size (the size of its typing derivation, if
it has one), to compare the number that the kernel accepts with the number
of derivations. With the signature of the kernel's tests (Bool, Nat, and
List), it runs all the derivations up to a size, and uniform samples of a
larger size, of HasType and of Reducible (terms that take a step). Then it
draws derivations of at most a larger size with the backtracking generator.
-}
module Main (main) where

import Control.Monad (forM_, replicateM)
import qualified Data.Map.Strict as Map
import qualified Data.Text as Text
import System.CPUTime (getCPUTime)
import System.Environment (getArgs)
import System.Exit (exitFailure)
import System.IO (BufferMode (LineBuffering), hSetBuffering, stdout)
import Test.QuickCheck (generate)
import Text.Printf (printf)

import DHCore.Check (Checked (..), SynthDec (..), checkClosed, derivSize, wfDeclsSize)
import DHCore.Eval (StepsTo (..))
import DHCore.Expr (Expr (..))
import DHCore.Run (EvalResult (..), eval)
import DHCore.Type (Ty (..))
import DHCore.Typing (Decl (..), Sig)
import Data.CFTA.Gen.Dependent.Index (Equations, Index (..), Name)
import Data.CFTA.Gen.Dependent.Relation (
    Derivation (..),
    Rule,
    arbitraryDerivation,
    countOfSize,
    countsUpTo,
    derivationsUpTo,
    modeErrors,
    sampleOfSize,
 )
import Data.Nat.Dependent (Nat (..))
import Kernel (baseSignature, nil, withModes, zero)

toNat :: Index -> Maybe Nat
toNat (ICon name []) | name == Text.pack "Zero" = Just Zero
toNat (ICon name [n]) | name == Text.pack "Succ" = Succ <$> toNat n
toNat _ = Nothing

toTy :: Index -> Maybe Ty
toTy (ICon name args) = case (Text.unpack name, args) of
    ("TVar", [x]) -> TVar <$> toNat x
    ("TArr", [a, b]) -> TArr <$> toTy a <*> toTy b
    ("TAll", [b]) -> TAll <$> toTy b
    ("TCon", [d, ts]) -> TCon <$> toNat d <*> (toList ts >>= mapM toTy)
    _ -> Nothing
toTy _ = Nothing

toList :: Index -> Maybe [Index]
toList (ICon name []) | name == Text.pack "[]" = Just []
toList (ICon name [x, xs]) | name == Text.pack ":" = (x :) <$> toList xs
toList _ = Nothing

toSig :: Index -> Maybe Sig
toSig index = toList index >>= mapM toDecl
  where
    toDecl (ICon name [k, cs]) | name == Text.pack "MkDecl" = MkDecl <$> toNat k <*> (toList cs >>= mapM (\fs -> toList fs >>= mapM toTy))
    toDecl _ = Nothing

toExpr :: Index -> Maybe Expr
toExpr (ICon name args) = case (Text.unpack name, args) of
    ("EVar", [x]) -> EVar <$> toNat x
    ("ELam", [a, e]) -> ELam <$> toTy a <*> toExpr e
    ("EApp", [f, e]) -> EApp <$> toExpr f <*> toExpr e
    ("ETLam", [e]) -> ETLam <$> toExpr e
    ("ETApp", [e, t]) -> ETApp <$> toExpr e <*> toTy t
    ("ECon", [d, i, ts, es]) -> ECon <$> toNat d <*> toNat i <*> (toList ts >>= mapM toTy) <*> (toList es >>= mapM toExpr)
    ("ECase", [e, r, alts]) -> ECase <$> toExpr e <*> toTy r <*> (toList alts >>= mapM toExpr)
    ("ELet", [a, e, b]) -> ELet <$> toTy a <*> toExpr e <*> toExpr b
    ("EFix", [a, e]) -> EFix <$> toTy a <*> toExpr e
    _ -> Nothing
toExpr _ = Nothing

traceLength :: StepsTo e e' -> Int
traceLength StepsRefl = 0
traceLength (StepsCons _ ss) = 1 + traceLength ss

-- | The kernel's type of a closed expression, and the number of steps to a value (Nothing: out of fuel).
kernel :: Sig -> Expr -> Maybe (Ty, Maybe Int)
kernel sig e = case checkClosed sig e of
    WellFormed w (Typed a d) ->
        wfDeclsSize w `seq` derivSize d `seq` case eval sig w 1000 e d of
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
            <> [ ELet a e b
               | k <- [1 .. s - 3]
               , a <- rawTys !! k
               , l <- [1 .. s - 2 - k]
               , e <- rawExprs !! l
               , b <- rawExprs !! (s - 1 - k - l)
               ]
            <> [EFix a e | k <- [1 .. s - 2], a <- rawTys !! k, e <- rawExprs !! (s - 1 - k)]

-- | What the kernel says about a derivation of HasType sig Zero [] e a.
outcome :: Derivation -> String
outcome derivation = case derivationIndices derivation of
    [sig, _, _, e, a] -> case (toSig sig, toExpr e, toTy a) of
        (Just sig', Just e', Just a') -> case kernel sig' e' of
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

-- | The outcomes of some derivations, for each size.
report :: String -> [(Int, Derivation)] -> IO ()
report label derivations =
    forM_ (Map.toList (Map.fromListWith (+) [((size, outcome d), 1 :: Int) | (size, d) <- derivations])) $ \((size, result), count) ->
        printf "%s, size %2d: %7d %s\n" label size count result

main :: IO ()
main = do
    hSetBuffering stdout LineBuffering
    [rulesFile, maxSizeText, rawSizeText, baseSizeText, sampleSizeText, samplesText, boundText, drawsText, fuelText] <-
        getArgs
    (rules, equations) <- read <$> readFile rulesFile :: IO (Map.Map Name [Rule], Equations)
    let relations = withModes rules
    case modeErrors relations of
        [] -> pure ()
        problems -> mapM_ (putStrLn . Text.unpack) problems >> exitFailure
    let maxSize = read maxSizeText
        rawSize = read rawSizeText
        baseSize = read baseSizeText
        sampleSize = read sampleSizeText
        samples = read samplesText
        hasType = Text.pack "HasType"
        empty = [nil, zero, nil]
        base = [baseSignature, zero, nil]
    start <- getCPUTime
    let generated = derivationsUpTo equations relations hasType empty maxSize
    report "empty signature" [(size, d) | (size, ds) <- generated, d <- ds]
    afterEmpty <- getCPUTime
    printf "all derivations up to %d with the empty signature: %.2f s of CPU time\n" maxSize (seconds start afterEmpty)
    let generatedCounts = Map.fromList [(size, length ds) | (size, ds) <- generated]
    forM_ [1 .. rawSize] $ \size -> do
        let raw = rawExprs !! size
            accepted = length [() | e <- raw, Just _ <- [kernel [] e]]
            expected = Map.findWithDefault 0 size generatedCounts
        printf
            "size %2d: %8d raw expressions, %6d accepted by the kernel, %6d derivations%s\n"
            size
            (length raw)
            accepted
            expected
            (if accepted == expected then "" else "  MISMATCH" :: String)
    beforeBase <- getCPUTime
    let withBase = derivationsUpTo equations relations hasType base baseSize
    report "base signature" [(size, d) | (size, ds) <- withBase, d <- ds]
    afterBase <- getCPUTime
    printf "all derivations up to %d with the base signature: %.2f s of CPU time\n" baseSize (seconds beforeBase afterBase)
    let counts = countsUpTo equations relations hasType base sampleSize
    case sampleOfSize counts sampleSize of
        Nothing -> printf "size %d: no derivation\n" sampleSize
        Just gen -> do
            drawn <- replicateM samples (generate gen)
            report "base signature, sampled" [(sampleSize, d) | d <- drawn]
            afterSamples <- getCPUTime
            printf
                "%d samples of size %d among %d derivations: %.2f s of CPU time\n"
                samples
                sampleSize
                (countOfSize counts sampleSize)
                (seconds afterBase afterSamples)
    let reducible = countsUpTo equations relations (Text.pack "Reducible") base sampleSize
    beforeReducible <- getCPUTime
    case sampleOfSize reducible sampleSize of
        Nothing -> printf "size %d: no reducible derivation\n" sampleSize
        Just gen -> do
            drawn <- replicateM samples (generate gen)
            report "base signature, sampled from Reducible" [(sampleSize, d) | d <- drawn]
            afterReducible <- getCPUTime
            printf
                "%d samples of size %d among %d derivations of Reducible: %.2f s of CPU time\n"
                samples
                sampleSize
                (countOfSize reducible sampleSize)
                (seconds beforeReducible afterReducible)
    let bound = read boundText
        draws = read drawsText
        fuel = read fuelText
    forM_ ["HasType", "Reducible"] $ \relation -> do
        beforeDraws <- getCPUTime
        drawn <- replicateM draws (generate (arbitraryDerivation equations relations fuel (Text.pack relation) base bound))
        let found = [d | Just d <- drawn]
            sizes = map derivationSize found
        report ("base signature, " <> relation <> " drawn by backtracking") [(0, d) | d <- found]
        afterDraws <- getCPUTime
        printf
            "%s: %d of %d draws found a derivation of at most size %d (sizes %d to %d, mean %.1f): %.2f s of CPU time\n"
            relation
            (length found)
            draws
            bound
            (if null sizes then 0 else minimum sizes)
            (if null sizes then 0 else maximum sizes)
            (if null sizes then 0 else fromIntegral (sum sizes) / fromIntegral (length sizes) :: Double)
            (seconds beforeDraws afterDraws)

-- | The number of rules in a derivation.
derivationSize :: Derivation -> Int
derivationSize derivation = 1 + sum (map derivationSize (derivationPremises derivation))
