{-# LANGUAGE PatternSynonyms #-}

module Data.CFTA.SlottedEGraphSpec (spec) where

import qualified Data.IntSet as IntSet
import qualified Data.Map.Strict as Map
import Data.Maybe (isJust, isNothing)
import Test.Hspec (Spec, describe, it, shouldBe)
import Test.QuickCheck (Gen, elements, forAll, oneof, property)

import Data.CFTA.EGraph (SortPattern (..))
import Data.CFTA.SlottedEGraph
import Data.CFTA.Term (pattern Node)

lam :: Slot -> SlottedTerm String -> SlottedTerm String
lam s body = STBind "Lam" s [] body

app :: SlottedTerm String -> SlottedTerm String -> SlottedTerm String
app f a = STApp "App" [f, a]

forallT :: Slot -> SlottedTerm String -> SlottedTerm String -> SlottedTerm String
forallT s k body = STBind "ForAll" s [k] body

add :: SlottedTerm String -> SlottedTerm String -> SlottedTerm String
add a b = STApp "Add" [a, b]

mul :: SlottedTerm String -> SlottedTerm String -> SlottedTerm String
mul a b = STApp "Mul" [a, b]

zero :: SlottedTerm String
zero = STApp "Zero" []

emptyUnsorted :: SlottedEGraph () String
emptyUnsorted = emptySlottedEGraph

genSlot :: Gen Slot
genSlot = Slot <$> elements [0, 1, 2, 3, 4]

genClosedLam :: Gen (Slot, Slot, SlottedTerm String)
genClosedLam = do
    s1 <- genSlot
    s2 <- elements (filter (/= s1) [Slot 0, Slot 1, Slot 2, Slot 3, Slot 4])
    body <-
        oneof
            [ pure (add (STVar s1) (STVar s2))
            , pure (app (STVar s1) (STVar s2))
            , pure (STVar s1)
            ]
    pure (s1, s2, lam s1 (lam s2 body))

spec :: Spec
spec = describe "Data.CFTA.SlottedEGraph" $ do
    it "shares alpha-equivalent lambdas in a single e-class" $ do
        let t1 = lam (Slot 10) (lam (Slot 11) (add (STVar (Slot 10)) (STVar (Slot 11))))
            t2 = lam (Slot 99) (lam (Slot 42) (add (STVar (Slot 99)) (STVar (Slot 42))))
            (a1, g1) = addSlottedTerm t1 emptyUnsorted
            (a2, g2) = addSlottedTerm t2 g1
        equivalentApplied g2 a1 a2 `shouldBe` True
        aiClass (findApplied g2 a1) `shouldBe` aiClass (findApplied g2 a2)
        slotsOf g2 (aiClass a1) `shouldBe` IntSet.empty

    it "shares alpha-equivalent open lambdas with distinct free slots via different SlotMaps" $ do
        let x = Slot 1
            y = Slot 2
            z = Slot 3
            w = Slot 4
            t1 = lam x (add (STVar x) (STVar y))
            t2 = lam z (add (STVar z) (STVar w))
            (a1, g1) = addSlottedTerm t1 emptyUnsorted
            (a2, g2) = addSlottedTerm t2 g1
        aiClass (findApplied g2 a1) `shouldBe` aiClass (findApplied g2 a2)
        equivalentApplied g2 a1 a2 `shouldBe` False

    it "shares alpha-equivalent Dependent Haskell ForAll types" $ do
        let a = Slot 1
            b = Slot 2
            nat = STApp "Nat" []
            vec s = STApp "Vec" [STApp "Int" [], STVar s]
            ty1 = forallT a nat (vec a)
            ty2 = forallT b nat (vec b)
            (id1, g1) = addSlottedTerm ty1 emptyUnsorted
            (id2, g2) = addSlottedTerm ty2 g1
        equivalentApplied g2 id1 id2 `shouldBe` True

    it "prunes redundant slots and propagates pruning upward to enclosing terms" $ do
        let x = Slot 10
            y = Slot 20
            (mx0, g1) = addSlottedTerm (mul (STVar x) zero) emptyUnsorted
            (my0, g2) = addSlottedTerm (mul (STVar y) zero) g1
            (fx, g3) = addSlottedTerm (STApp "f" [mul (STVar x) zero]) g2
            (fy, g4) = addSlottedTerm (STApp "f" [mul (STVar y) zero]) g3
            (z, g5) = addSlottedTerm zero g4
            g6 = mergeApplied mx0 z g5
        slotsOf g6 (aiClass (findApplied g6 mx0)) `shouldBe` IntSet.empty
        equivalentApplied g6 my0 z `shouldBe` True
        slotsOf g6 (aiClass (findApplied g6 fx)) `shouldBe` IntSet.empty
        equivalentApplied g6 fx fy `shouldBe` True

    it "tracks self-symmetries (automorphism group) for commutativity and collapses symmetric binders" $ do
        let x = Slot 1
            y = Slot 2
            (axy, g1) = addSlottedTerm (add (STVar x) (STVar y)) emptyUnsorted
            (ayx, g2) = addSlottedTerm (add (STVar y) (STVar x)) g1
            (l1, g3) = addSlottedTerm (lam x (lam y (add (STVar x) (STVar y)))) g2
            (l2, g4) = addSlottedTerm (lam x (lam y (add (STVar y) (STVar x)))) g3
            g5 = mergeApplied axy ayx g4
            addClass = aiClass (findApplied g5 axy)
        groupSize (symmetriesOf g5 addClass) `shouldBe` 2
        equivalentApplied g5 axy ayx `shouldBe` True
        equivalentApplied g5 l1 l2 `shouldBe` True

    it "performs capture-avoiding beta-reduction without variable capture" $ do
        let x = Slot 1
            y = Slot 2
            redex = app (lam x (lam y (add (STVar x) (STVar y)))) (STVar y)
            z = Slot 3
            expected = lam z (add (STVar y) (STVar z))
            captured = lam z (add (STVar z) (STVar z))
            (rId, g1) = addSlottedTerm redex emptyUnsorted
            (eId, g2) = addSlottedTerm expected g1
            (cId, g3) = addSlottedTerm captured g2
            (g4, _) = saturateSlotted defaultSlottedLimits [SlottedRule (applyBetaStep "App" "Lam")] g3
        equivalentApplied g4 rId eId `shouldBe` True
        equivalentApplied g4 rId cId `shouldBe` False

    it "performs eta-reduction iff the bound slot is not free in the function" $ do
        let x = Slot 1
            f = Slot 2
            etaGood = lam x (app (STVar f) (STVar x))
            etaBad = lam x (app (STVar x) (STVar x))
            (goodId, g1) = addSlottedTerm etaGood emptyUnsorted
            (fId, g2) = addSlottedTerm (STVar f) g1
            (badId, g3) = addSlottedTerm etaBad g2
            (xId, g4) = addSlottedTerm (STVar x) g3
            (g5, _) = saturateSlotted defaultSlottedLimits [SlottedRule (applyEtaStep "App" "Lam")] g4
        equivalentApplied g5 goodId fId `shouldBe` True
        equivalentApplied g5 badId xId `shouldBe` False

    it "extracts minimal terms after beta-reduction" $ do
        let x = Slot 1
            y = Slot 2
            redex = app (lam x (STVar x)) (STVar y)
            (rId, g1) = addSlottedTerm redex emptyUnsorted
            (g2, _) = saturateSlotted defaultSlottedLimits [SlottedRule (applyBetaStep "App" "Lam")] g1
        extractSlotted g2 rId `shouldBe` Just (1, STVar y)

    it "enforces sorts: distinct sorts never merge and sortOfSlotted recovers the sort" $ do
        let natSort = Node "Nat" []
            boolSort = Node "Bool" []
            g0 = emptySlottedEGraph :: SlottedEGraph String String
            (a1, g1) = addSlottedTermWithSort (Just natSort) (STApp "Zero" []) g0
            (a2, g2) = addSlottedTermWithSort (Just natSort) (STApp "AltZero" []) g1
            (b1, g3) = addSlottedTermWithSort (Just boolSort) (STApp "False" []) g2
        sortOfSlotted g3 (aiClass a1) `shouldBe` Just natSort
        sortOfSlotted g3 (aiClass b1) `shouldBe` Just boolSort
        isNothing (mergeAppliedMaybe a1 b1 g3) `shouldBe` True
        isJust (mergeAppliedMaybe a1 a2 g3) `shouldBe` True

    it "matches slotted patterns with ematchSlotted and applies declarative slottedRewriteWhen" $ do
        let x = Slot 1
            y = Slot 2
            nat = STApp "Nat" []
            -- Vacuous forall: forall (x :: Nat). Vec Int y  ==>  Vec Int y  (x not in slots(body))
            vacForall = forallT x nat (STApp "Vec" [STApp "Int" [], STVar y])
            -- Non-vacuous forall: forall (x :: Nat). Vec Int x  =/=>  Vec Int x
            depForall = forallT x nat (STApp "Vec" [STApp "Int" [], STVar x])
            bodyConst = STApp "Vec" [STApp "Int" [], STVar y]
            (vacId, g1) = addSlottedTerm vacForall emptyUnsorted
            (depId, g2) = addSlottedTerm depForall g1
            (constId, g3) = addSlottedTerm bodyConst g2
            pat = SPBind "ForAll" "x" [SPVar "k"] (SPVar "body")
            vacRule =
                slottedRewriteWhen
                    pat
                    (SPVar "body")
                    ( \m -> case (Map.lookup "x" (smSlots m), Map.lookup "body" (smTerms m)) of
                        (Just bx, Just bodyAid) -> not (slotInCodomain bx (aiMap bodyAid))
                        _ -> False
                    )
            matches = ematchSlotted g3 pat
        length matches `shouldBe` 2
        let (g4, _) = saturateSlotted defaultSlottedLimits [vacRule] g3
        equivalentApplied g4 vacId constId `shouldBe` True
        equivalentApplied g4 depId constId `shouldBe` False

    it "matches sorted patterns with SPSorted in ematchSlotted" $ do
        let natSort = Node "Nat" []
            boolSort = Node "Bool" []
            g0 = emptySlottedEGraph :: SlottedEGraph String String
            (_, g1) = addSlottedTermWithSort (Just natSort) (STApp "Zero" []) g0
            (_, g2) = addSlottedTermWithSort (Just boolSort) (STApp "Zero" []) g1
            natMatches = ematchSlotted g2 (SPSorted (SNode "Nat" []) (SPApp "Zero" []))
        length natMatches `shouldBe` 1

    it "QuickCheck: alpha-renaming any closed 2-binder lambda lands in the exact same e-class" $
        property $
            forAll genClosedLam $ \(s1, s2, t1) ->
                let s1' = Slot (unSlot s1 + 50)
                    s2' = Slot (unSlot s2 + 60)
                    t2 = renameClosed s1 s1' (renameClosed s2 s2' t1)
                    (a1, g1) = addSlottedTerm t1 emptyUnsorted
                    (a2, g2) = addSlottedTerm t2 g1
                 in equivalentApplied g2 a1 a2 && slottedClassCount g2 == slottedClassCount g1

    it "QuickCheck: redundant-slot pruning leaves empty slot set for constant merges" $
        property $
            forAll genSlot $ \s ->
                let (mId, g1) = addSlottedTerm (mul (STVar s) zero) emptyUnsorted
                    (zId, g2) = addSlottedTerm zero g1
                    g3 = mergeApplied mId zId g2
                 in IntSet.null (slotsOf g3 (aiClass (findApplied g3 mId)))
                        && equivalentApplied g3 mId zId

renameClosed :: Slot -> Slot -> SlottedTerm String -> SlottedTerm String
renameClosed from to = go
  where
    r s = if s == from then to else s
    go (STVar s) = STVar (r s)
    go (STApp f args) = STApp f (map go args)
    go (STBind f b outer body) = STBind f (r b) (map go outer) (go body)
