{-# LANGUAGE AllowAmbiguousTypes, DataKinds, DependentTypes, NoImplicitPrelude, GADTs, NoListTuplePuns, TypeOperators #-}
-- | The step cases that cfta-proof-search finds for the Lists chapter of
-- PLFH. A lemma that a candidate only uses has no proof here. Where the fork
-- rejects the first candidate, the body is the term form of the same
-- derivation, the second candidate (Note [Writing a proof as a term]): GHC
-- does not use the given of a stuck call from right to left, and it rejects
-- a call as a retained argument in a case scrutinee (pita-notes.md, entry 5).
module ListChecks where

import Data.Nat.Dependent (Nat (..), plus)
import Data.Type.Equality.Dependent ((:~:) (..), cong, sym, trans)
import ListDefs (foldr (..), map (..), rev (..), shunt (..))
import Prelude (undefined)
import Prelude.Dependent hiding (map)
import GHC.Types (List)

plusAssoc :: foreach (m :: Nat) -> foreach (n :: Nat) -> foreach (p :: Nat) -> plus (plus m n) p :~: plus m (plus n p)
plusAssoc = undefined

appendAssoc :: forall a. foreach (xs :: List a) -> foreach (ys :: List a) -> foreach (zs :: List a) -> ((xs ++ ys) ++ zs) :~: (xs ++ (ys ++ zs))
appendAssoc [] _ _ = Refl
appendAssoc (x : xs) ys zs = case appendAssoc xs ys zs of Refl -> Refl

appendNilR :: forall a. foreach (xs :: List a) -> (xs ++ []) :~: xs
appendNilR [] = Refl
appendNilR (x : xs) = case appendNilR xs of Refl -> Refl

mapAppend :: forall a b. foreach (f :: a -> b) -> foreach (xs :: List a) -> foreach (ys :: List a) -> map f (xs ++ ys) :~: (map f xs ++ map f ys)
mapAppend _ [] _ = Refl
mapAppend f (x : xs) ys = case mapAppend f xs ys of Refl -> Refl

revAppend :: forall a. foreach (xs :: List a) -> foreach (ys :: List a) -> rev (xs ++ ys) :~: (rev ys ++ rev xs)
revAppend [] ys = sym (appendNilR (rev ys))
revAppend (x : xs) ys = case revAppend xs ys of Refl -> case appendAssoc (rev ys) (rev xs) [x] of Refl -> Refl

revInvolutive :: forall a. foreach (xs :: List a) -> rev (rev xs) :~: xs
revInvolutive [] = Refl
revInvolutive (x : xs) = case revAppend (rev xs) [x] of Refl -> case revInvolutive xs of Refl -> Refl

shuntRev :: forall a. foreach (xs :: List a) -> foreach (ys :: List a) -> shunt xs ys :~: (rev xs ++ ys)
shuntRev [] _ = Refl
shuntRev (x : xs) ys = case shuntRev xs (x : ys) of Refl -> case appendAssoc (rev xs) [x] ys of Refl -> Refl

foldrPlusSeed :: foreach (xs :: List Nat) -> foreach (z :: Nat) -> foldr plus z xs :~: plus (foldr plus 'Zero xs) z
foldrPlusSeed [] _ = Refl
foldrPlusSeed (x : xs) z = trans (cong (plus x) (foldrPlusSeed xs z)) (sym (plusAssoc x (foldr plus Zero xs) z))

foldrPlusAppend :: foreach (xs :: List Nat) -> foreach (ys :: List Nat) -> foldr plus 'Zero (xs ++ ys) :~: plus (foldr plus 'Zero xs) (foldr plus 'Zero ys)
foldrPlusAppend [] _ = Refl
foldrPlusAppend (x : xs) ys = trans (cong (plus x) (foldrPlusAppend xs ys)) (sym (plusAssoc x (foldr plus Zero xs) (foldr plus Zero ys)))

revAppendSplit :: forall a. foreach (xs :: List a) -> foreach (ys :: List a) -> rev (xs ++ ys) :~: (rev ys ++ rev xs)
revAppendSplit xs ys = case xs of { [] -> sym (appendNilR (rev ys)); x : xs' -> (case revAppendSplit xs' ys of Refl -> case appendAssoc (rev ys) (rev xs') [x] of Refl -> Refl) }

-- The term form of the step case of revInvolutive, with a promoted cons.
revInvolutiveTerm :: forall a. foreach (xs :: List a) -> rev (rev xs) :~: xs
revInvolutiveTerm [] = Refl
revInvolutiveTerm (x : xs) = trans (revAppend (rev xs) [x]) (cong ((:) x) (revInvolutiveTerm xs))
