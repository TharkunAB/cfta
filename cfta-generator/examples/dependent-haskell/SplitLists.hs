{-# LANGUAGE AllowAmbiguousTypes, DataKinds, DependentTypes, GADTs, TypeOperators #-}
module SplitLists where
import Data.List.Dependent (size, (++))
import Data.Nat.Dependent (plus)
import Data.Nat.Dependent.Properties (plusSucc)
import Data.Type.Equality.Dependent ((:~:) (..))
import PitaDefs (revOnto (..))
import GHC.Types (List)
lengthAppend :: forall a. foreach (xs :: List a) -> foreach (ys :: List a) -> size (xs ++ ys) :~: plus (size xs) (size ys)
lengthAppend xs ys = case xs of { [] -> Refl; x : xs' -> (case lengthAppend xs' ys of Refl -> Refl) }
lengthReverseOnto :: forall a. foreach (xs :: List a) -> foreach (acc :: List a) -> size (revOnto xs acc) :~: plus (size xs) (size acc)
lengthReverseOnto xs acc = case xs of { [] -> Refl; x : xs' -> (case lengthReverseOnto xs' (x : acc) of Refl -> case plusSucc (size xs') (size acc) of Refl -> Refl) }
