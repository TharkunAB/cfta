module Data.CFTA.SlottedEGraphSpec (spec) where

import qualified Data.IntSet as IntSet
import Test.Hspec (Spec, describe, it, shouldBe)
import Test.QuickCheck (Gen, elements, forAll, oneof, property)

import Data.CFTA.SlottedEGraph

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
            (a1, g1) = addSlottedTerm t1 emptySlottedEGraph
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
            (a1, g1) = addSlottedTerm t1 emptySlottedEGraph
            (a2, g2) = addSlottedTerm t2 g1
        -- Same underlying e-class, different slot instantiations!
        aiClass (findApplied g2 a1) `shouldBe` aiClass (findApplied g2 a2)
        equivalentApplied g2 a1 a2 `shouldBe` False

    it "shares alpha-equivalent Dependent Haskell ForAll types" $ do
        let a = Slot 1
            b = Slot 2
            nat = STApp "Nat" []
            vec s = STApp "Vec" [STApp "Int" [], STVar s]
            ty1 = forallT a nat (vec a)
            ty2 = forallT b nat (vec b)
            (id1, g1) = addSlottedTerm ty1 emptySlottedEGraph
            (id2, g2) = addSlottedTerm ty2 g1
        equivalentApplied g2 id1 id2 `shouldBe` True

    it "prunes redundant slots and propagates pruning upward to enclosing terms" $ do
        let x = Slot 10
            y = Slot 20
            (mx0, g1) = addSlottedTerm (mul (STVar x) zero) emptySlottedEGraph
            (my0, g2) = addSlottedTerm (mul (STVar y) zero) g1
            (fx, g3) = addSlottedTerm (STApp "f" [mul (STVar x) zero]) g2
            (fy, g4) = addSlottedTerm (STApp "f" [mul (STVar y) zero]) g3
            (z, g5) = addSlottedTerm zero g4
            -- Merge mul x 0 == 0: slot x is redundant!
            g6 = mergeApplied mx0 z g5
        slotsOf g6 (aiClass (findApplied g6 mx0)) `shouldBe` IntSet.empty
        equivalentApplied g6 my0 z `shouldBe` True
        -- Redundant slot pruning propagates upward through f(_): f(mul x 0) == f(mul y 0)!
        slotsOf g6 (aiClass (findApplied g6 fx)) `shouldBe` IntSet.empty
        equivalentApplied g6 fx fy `shouldBe` True

    it "tracks self-symmetries (automorphism group) for commutativity and collapses symmetric binders" $ do
        let x = Slot 1
            y = Slot 2
            (axy, g1) = addSlottedTerm (add (STVar x) (STVar y)) emptySlottedEGraph
            (ayx, g2) = addSlottedTerm (add (STVar y) (STVar x)) g1
            (l1, g3) = addSlottedTerm (lam x (lam y (add (STVar x) (STVar y)))) g2
            (l2, g4) = addSlottedTerm (lam x (lam y (add (STVar y) (STVar x)))) g3
            -- Commutativity self-union on Add's e-class:
            g5 = mergeApplied axy ayx g4
            addClass = aiClass (findApplied g5 axy)
        groupSize (symmetriesOf g5 addClass) `shouldBe` 2
        equivalentApplied g5 axy ayx `shouldBe` True
        -- Because Add's class now has symmetry (s0 s1), \x y -> add x y == \x y -> add y x!
        equivalentApplied g5 l1 l2 `shouldBe` True

    it "performs capture-avoiding beta-reduction without variable capture" $ do
        let x = Slot 1
            y = Slot 2
            -- (\x -> \y -> add x y) y   must reduce to   \y' -> add y y'  (NOT \y -> add y y!)
            redex = app (lam x (lam y (add (STVar x) (STVar y)))) (STVar y)
            z = Slot 3
            expected = lam z (add (STVar y) (STVar z))
            captured = lam z (add (STVar z) (STVar z))
            (rId, g1) = addSlottedTerm redex emptySlottedEGraph
            (eId, g2) = addSlottedTerm expected g1
            (cId, g3) = addSlottedTerm captured g2
            (g4, _) = saturateSlotted defaultSlottedLimits [SlottedRule (applyBetaStep "App" "Lam")] g3
        equivalentApplied g4 rId eId `shouldBe` True
        equivalentApplied g4 rId cId `shouldBe` False

    it "performs eta-reduction iff the bound slot is not free in the function" $ do
        let x = Slot 1
            f = Slot 2
            -- \x -> f x  ==>  f  (x not in slots(f))
            etaGood = lam x (app (STVar f) (STVar x))
            -- \x -> x x  =/=> x  (x IS free in x)
            etaBad = lam x (app (STVar x) (STVar x))
            (goodId, g1) = addSlottedTerm etaGood emptySlottedEGraph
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
            (rId, g1) = addSlottedTerm redex emptySlottedEGraph
            (g2, _) = saturateSlotted defaultSlottedLimits [SlottedRule (applyBetaStep "App" "Lam")] g1
        extractSlotted g2 rId `shouldBe` Just (1, STVar y)

    it "QuickCheck: alpha-renaming any closed 2-binder lambda lands in the exact same e-class" $
        property $
            forAll genClosedLam $ \(s1, s2, t1) ->
                let s1' = Slot (unSlot s1 + 50)
                    s2' = Slot (unSlot s2 + 60)
                    t2 = renameClosed s1 s1' (renameClosed s2 s2' t1)
                    (a1, g1) = addSlottedTerm t1 emptySlottedEGraph
                    (a2, g2) = addSlottedTerm t2 g1
                 in equivalentApplied g2 a1 a2 && slottedClassCount g2 == slottedClassCount g1

    it "QuickCheck: redundant-slot pruning leaves empty slot set for constant merges" $
        property $
            forAll genSlot $ \s ->
                let (mId, g1) = addSlottedTerm (mul (STVar s) zero) emptySlottedEGraph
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
