{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE PatternSynonyms #-}

module Data.CFTA.EGraph.ProofSpec (spec) where

import qualified Data.Map.Strict as Map
import Data.Maybe (fromMaybe)
import Test.Hspec (Spec, describe, expectationFailure, it, shouldBe, shouldSatisfy)
import Test.QuickCheck (Gen, choose, elements, forAll, oneof, property, vectorOf)

import Data.CFTA.EGraph (Limits (..), Pattern (..), Report (..), Stop (..), defaultLimits)
import Data.CFTA.EGraph.Proof
import Data.CFTA.Term (Term, pattern Node)

addP :: Pattern () String -> Pattern () String -> Pattern () String
addP a b = PNode "plus" [a, b]

zeroP :: Pattern () String
zeroP = PNode "Zero" []

succP :: Pattern () String -> Pattern () String
succP a = PNode "Succ" [a]

addT :: Term String -> Term String -> Term String
addT a b = Node "plus" [a, b]

zeroT :: Term String
zeroT = Node "Zero" []

succT :: Term String -> Term String
succT a = Node "Succ" [a]

varT :: String -> Term String
varT v = Node v []

natRules :: [NamedRule String () String]
natRules =
    namedEquation "plusAssoc" (addP (addP "x" "y") "z") (addP "x" (addP "y" "z"))
        ++ namedEquation "plusComm" (addP "x" "y") (addP "y" "x")
        ++ namedEquation "plusZeroL" (addP zeroP "x") "x"
        ++ namedEquation "plusZeroR" (addP "x" zeroP) "x"
        ++ namedEquation "plusSuccL" (addP (succP "x") "y") (succP (addP "x" "y"))

lookupNatRule :: [NamedRule String () String] -> String -> Direction -> Maybe (Pattern () String, Pattern () String)
lookupNatRule rs label dir =
    Map.lookup
        (label, dir)
        (Map.fromList [((namedRuleLabel r, namedRuleDirection r), (namedRuleLeft r, namedRuleRight r)) | r <- rs])

genAcTerm :: Int -> Gen (Term String)
genAcTerm depth
    | depth <= 0 = varT <$> elements ["n", "m", "k"]
    | otherwise =
        oneof
            [ varT <$> elements ["n", "m", "k"]
            , addT <$> genAcTerm (depth - 1) <*> genAcTerm (depth - 1)
            ]

spec :: Spec
spec = describe "Data.CFTA.EGraph.Proof" $ do
    it "proves and independently verifies AC rearrangement plus n (plus m k) == plus (plus k n) m" $ do
        let lhs = addT (varT "n") (addT (varT "m") (varT "k"))
            rhs = addT (addT (varT "k") (varT "n")) (varT "m")
            (a, g1) = addProofTerm lhs (emptyProofEGraph :: ProofEGraph String () String)
            (b, g2) = addProofTerm rhs g1
            (g3, rep) = saturateUntilEqualWithProof (Limits 8 2000 500) natRules a b g2
        reportStop rep `shouldBe` Equal
        case explain g3 a b of
            Nothing -> expectationFailure "expected a proof tree"
            Just pt -> do
                verifyProof (lookupNatRule natRules) pt `shouldBe` Right (lhs, rhs)
                proofSize pt `shouldSatisfy` (> 0)

    it "proves and verifies congruence over Succ and plusZeroR" $ do
        let lhs = addT (succT (varT "m")) zeroT
            rhs = succT (varT "m")
            (a, g1) = addProofTerm lhs (emptyProofEGraph :: ProofEGraph String () String)
            (b, g2) = addProofTerm rhs g1
            (g3, rep) = saturateUntilEqualWithProof (Limits 6 1000 500) natRules a b g2
        reportStop rep `shouldBe` Equal
        case explain g3 a b of
            Nothing -> expectationFailure "expected a proof tree"
            Just pt -> verifyProof (lookupNatRule natRules) pt `shouldBe` Right (lhs, rhs)

    it "returns Nothing when two terms are not provably equal" $ do
        let lhs = addT (varT "m") (succT zeroT)
            rhs = varT "m"
            (a, g1) = addProofTerm lhs (emptyProofEGraph :: ProofEGraph String () String)
            (b, g2) = addProofTerm rhs g1
            (g3, rep) = saturateUntilEqualWithProof (Limits 5 500 200) natRules a b g2
        reportStop rep `shouldSatisfy` (/= Equal)
        explain g3 a b `shouldBe` Nothing

    it "explains and verifies multi-step congruence closure merges" $ do
        let t1 = Node "f" [Node "g" [varT "a"]]
            t2 = Node "f" [Node "g" [varT "b"]]
            (na, g1) = addProofTerm (varT "a") (emptyProofEGraph :: ProofEGraph String () String)
            (nb, g2) = addProofTerm (varT "b") g1
            (nt1, g3) = addProofTerm t1 g2
            (nt2, g4) = addProofTerm t2 g3
            g5 = fromMaybe g4 (mergeNodes "given_ab" na nb g4)
            lookupGiven "given_ab" Forward = Just (PNode "a" [], PNode "b" [])
            lookupGiven "given_ab" Backward = Just (PNode "b" [], PNode "a" [])
            lookupGiven _ _ = Nothing
        equivalentNodes g5 nt1 nt2 `shouldBe` True
        case explain g5 nt1 nt2 of
            Nothing -> expectationFailure "expected congruence proof"
            Just pt -> verifyProof lookupGiven pt `shouldBe` Right (t1, t2)

    it "QuickCheck: every AC equality proof passes independent verification" $
        property $
            forAll (vectorOf 2 (genAcTerm 2)) $ \case
                [t1, t2] ->
                    let (a, g1) = addProofTerm t1 (emptyProofEGraph :: ProofEGraph String () String)
                        (b, g2) = addProofTerm t2 g1
                        (g3, rep) = saturateUntilEqualWithProof (defaultLimits{limitIterations = 5, limitNodes = 800}) natRules a b g2
                     in case (reportStop rep, explain g3 a b) of
                            (Equal, Just pt) -> verifyProof (lookupNatRule natRules) pt == Right (t1, t2)
                            (Equal, Nothing) -> False
                            (_, _) -> True
                _ -> True

    it "QuickCheck: random congruence closure graphs always emit verified proofs" $
        property $
            forAll (choose (2 :: Int, 5)) $ \n ->
                forAll (vectorOf n (genAcTerm 1)) $ \ts ->
                    let (nids, g0) =
                            foldl'
                                (\(acc, g) t -> let (nid, g') = addProofTerm t g in (acc ++ [nid], g'))
                                ([], emptyProofEGraph :: ProofEGraph Int () String)
                                ts
                        edges = zip [0 :: Int ..] (zip nids (drop 1 nids))
                        g1 = foldl' (\g (idx, (u, v)) -> fromMaybe g (mergeNodes idx u v g)) g0 edges
                        ruleMap =
                            Map.fromList
                                [ ((idx, Forward), (termToPat (ts !! idx), termToPat (ts !! (idx + 1))))
                                | idx <- [0 .. length ts - 2]
                                ]
                                `Map.union` Map.fromList
                                    [ ((idx, Backward), (termToPat (ts !! (idx + 1)), termToPat (ts !! idx)))
                                    | idx <- [0 .. length ts - 2]
                                    ]
                        lookupR lbl dir = Map.lookup (lbl, dir) ruleMap
                     in case (nids, reverse nids, ts, reverse ts) of
                            (firstId : _, lastId : _, firstT : _, lastT : _) ->
                                case explain g1 firstId lastId of
                                    Just pt -> verifyProof lookupR pt == Right (firstT, lastT)
                                    Nothing -> False
                            _ -> True

termToPat :: Term String -> Pattern () String
termToPat (Node f cs) = PNode f (map termToPat cs)
