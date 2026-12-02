{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE PatternSynonyms #-}

{- | Benchmark comparing "Data.CFTA.EGraph" (fast sorted ECTA-backed e-graph)
against "Data.CFTA.EGraph.Proof" (proof-producing congruence closure and
equality saturation).

Measures CPU time, e-node counts, and extracted proof sizes across:
  * Associative-commutative (AC) rearrangements of 3, 4, and 5 variables,
  * Multi-theory list-length/append + AC addition proofs,
  * Classic Nieuwenhuis-Oliveras congruence closure chains.
-}
module Main (main) where

import Control.Exception (evaluate)
import Data.Maybe (fromMaybe)
import System.CPUTime (getCPUTime)
import Text.Printf (printf)

import Data.CFTA.EGraph (
    EGraph,
    Limits (..),
    Pattern (..),
    Report (..),
    Rule,
    Stop (..),
    addTerm,
    emptyEGraph,
    equation,
    saturateUntilEqual,
 )
import Data.CFTA.EGraph.Proof (
    NamedRule,
    ProofEGraph,
    addProofTerm,
    emptyProofEGraph,
    explain,
    mergeNodes,
    namedEquation,
    proofSize,
    saturateUntilEqualWithProof,
 )
import Data.CFTA.Term (Term, pattern Node)

addP :: Pattern () String -> Pattern () String -> Pattern () String
addP a b = PNode "plus" [a, b]

appP :: Pattern () String -> Pattern () String -> Pattern () String
appP a b = PNode "append" [a, b]

lenP :: Pattern () String -> Pattern () String
lenP a = PNode "len" [a]

addT :: Term String -> Term String -> Term String
addT a b = Node "plus" [a, b]

appT :: Term String -> Term String -> Term String
appT a b = Node "append" [a, b]

lenT :: Term String -> Term String
lenT a = Node "len" [a]

varT :: String -> Term String
varT s = Node s []

fastAcRules :: [Rule () String]
fastAcRules =
    equation (addP (addP "x" "y") "z") (addP "x" (addP "y" "z"))
        ++ equation (addP "x" "y") (addP "y" "x")

proofAcRules :: [NamedRule String () String]
proofAcRules =
    namedEquation "plusAssoc" (addP (addP "x" "y") "z") (addP "x" (addP "y" "z"))
        ++ namedEquation "plusComm" (addP "x" "y") (addP "y" "x")

fastMultiRules :: [Rule () String]
fastMultiRules =
    fastAcRules
        ++ equation (appP (appP "x" "y") "z") (appP "x" (appP "y" "z"))
        ++ equation (lenP (appP "x" "y")) (addP (lenP "x") (lenP "y"))

proofMultiRules :: [NamedRule String () String]
proofMultiRules =
    proofAcRules
        ++ namedEquation "appendAssoc" (appP (appP "x" "y") "z") (appP "x" (appP "y" "z"))
        ++ namedEquation "lenAppend" (lenP (appP "x" "y")) (addP (lenP "x") (lenP "y"))

runFastOne :: Limits -> [Rule () String] -> Term String -> Term String -> (Int, Int)
runFastOne lims fRules lhs rhs =
    let (a, g1) = addTerm lhs (emptyEGraph :: EGraph () String)
        (b, g2) = addTerm rhs g1
        (_, rep) = saturateUntilEqual lims fRules a b g2
     in (reportNodes rep, if reportStop rep == Equal then 1 else 0)
{-# NOINLINE runFastOne #-}

runProofOne :: Limits -> [NamedRule String () String] -> Term String -> Term String -> (Int, Int, Int)
runProofOne lims pRules lhs rhs =
    let (a, g1) = addProofTerm lhs (emptyProofEGraph :: ProofEGraph String () String)
        (b, g2) = addProofTerm rhs g1
        (g3, rep) = saturateUntilEqualWithProof lims pRules a b g2
        mbPt = if reportStop rep == Equal then explain g3 a b else Nothing
     in (reportNodes rep, maybe 0 proofSize mbPt, maybe 0 (const 1) mbPt)
{-# NOINLINE runProofOne #-}

benchPair ::
    String ->
    Int ->
    Limits ->
    [Rule () String] ->
    [NamedRule String () String] ->
    (Int -> (Term String, Term String)) ->
    IO ()
benchPair label repeats lims fRules pRules mkGoal = do
    goals <- mapM (evaluate . mkGoal) [1 .. repeats]
    t0 <- getCPUTime
    (fNodes, fOk) <- loopFast goals (0 :: Int) (0 :: Int)
    t1 <- getCPUTime
    (pNodes, pSteps, pOk) <- loopProof goals (0 :: Int) (0 :: Int) (0 :: Int)
    t2 <- getCPUTime
    let fSec = fromIntegral (t1 - t0) / (1e12 :: Double)
        pSec = fromIntegral (t2 - t1) / (1e12 :: Double)
        ratio = if fSec > 0 then pSec / fSec else 0
    printf
        "%-22s  repeats=%-4d  EGraph=%.4fs (nodes=%-5d ok=%d)  Proof=%.4fs (nodes=%-5d steps=%-3d ok=%d)  ratio=%.2fx\n"
        label
        repeats
        fSec
        (fNodes `div` repeats)
        fOk
        pSec
        (pNodes `div` repeats)
        (pSteps `div` repeats)
        pOk
        ratio
  where
    loopFast [] !ns !oks = pure (ns, oks)
    loopFast ((lhs, rhs) : rest) !ns !oks = do
        (n, ok) <- evaluate (runFastOne lims fRules lhs rhs)
        loopFast rest (ns + n) (oks + ok)

    loopProof [] !ns !st !oks = pure (ns, st, oks)
    loopProof ((lhs, rhs) : rest) !ns !st !oks = do
        (n, steps, ok) <- evaluate (runProofOne lims pRules lhs rhs)
        loopProof rest (ns + n) (st + steps) (oks + ok)

runCongOne :: Term String -> Term String -> Term String -> Term String -> (Int, Int)
runCongOne x term1 termK termK1 =
    let (nx, g1) = addProofTerm x (emptyProofEGraph :: ProofEGraph String () String)
        (nf1, g2) = addProofTerm term1 g1
        (nfk, g3) = addProofTerm termK g2
        (nfk1, g4) = addProofTerm termK1 g3
        g5 = fromMaybe g4 (mergeNodes "g1" nfk nx g4)
        g6 = fromMaybe g5 (mergeNodes "g2" nfk1 nx g5)
        mbPt = explain g6 nf1 nx
     in (maybe 0 proofSize mbPt, maybe 0 (const 1) mbPt)
{-# NOINLINE runCongOne #-}

benchCongClosure :: Int -> Int -> IO ()
benchCongClosure repeats chainLen = do
    goals <- mapM (evaluate . mkOne) [1 .. repeats]
    t0 <- getCPUTime
    (steps, oks) <- loop goals (0 :: Int) (0 :: Int)
    t1 <- getCPUTime
    let sec = fromIntegral (t1 - t0) / (1e12 :: Double)
    printf
        "%-22s  repeats=%-4d  Proof=%.4fs (steps=%-3d ok=%d)\n"
        ("cong-f^" ++ show chainLen ++ "-x")
        repeats
        sec
        (steps `div` repeats)
        oks
  where
    iterF :: Int -> Term String -> Term String
    iterF 0 t = t
    iterF k t = Node "f" [iterF (k - 1) t]
    mkOne salt =
        let x = varT ("x" ++ show salt)
         in (x, iterF 1 x, iterF chainLen x, iterF (chainLen + 1) x)

    loop [] !st !oks = pure (st, oks)
    loop ((x, t1, tk, tk1) : rest) !st !oks = do
        (s, ok) <- evaluate (runCongOne x t1 tk tk1)
        loop rest (st + s) (oks + ok)

main :: IO ()
main = do
    let lims = Limits 10 8000 1000
        v s salt = varT (s ++ show salt)
    putStrLn "=== Data.CFTA.EGraph vs Data.CFTA.EGraph.Proof overhead (un-floated, -O1) ==="
    benchPair "ac-3vars" 500 lims fastAcRules proofAcRules $ \k ->
        (addT (v "a" k) (addT (v "b" k) (v "c" k)), addT (addT (v "c" k) (v "a" k)) (v "b" k))
    benchPair "ac-4vars" 150 lims fastAcRules proofAcRules $ \k ->
        ( addT (v "a" k) (addT (v "b" k) (addT (v "c" k) (v "d" k)))
        , addT (addT (v "d" k) (v "b" k)) (addT (v "c" k) (v "a" k))
        )
    benchPair "ac-5vars" 30 lims fastAcRules proofAcRules $ \k ->
        ( addT (v "a" k) (addT (v "b" k) (addT (v "c" k) (addT (v "d" k) (v "e" k))))
        , addT (addT (v "e" k) (v "c" k)) (addT (v "a" k) (addT (v "d" k) (v "b" k)))
        )
    benchPair "ac-6vars" 10 lims fastAcRules proofAcRules $ \k ->
        ( addT (v "a" k) (addT (v "b" k) (addT (v "c" k) (addT (v "d" k) (addT (v "e" k) (v "f" k)))))
        , addT (addT (v "f" k) (v "d" k)) (addT (addT (v "b" k) (v "e" k)) (addT (v "c" k) (v "a" k)))
        )
    benchPair "len-append-ac-3" 200 lims fastMultiRules proofMultiRules $ \k ->
        ( lenT (appT (v "a" k) (appT (v "b" k) (v "c" k)))
        , addT (lenT (v "c" k)) (addT (lenT (v "a" k)) (lenT (v "b" k)))
        )
    benchCongClosure 2000 2
    benchCongClosure 2000 5
