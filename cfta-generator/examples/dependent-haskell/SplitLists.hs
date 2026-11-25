{-# LANGUAGE AllowAmbiguousTypes, DataKinds, ExperimentalDependentTypes, GADTs, TypeOperators #-}
module SplitLists where
import HaskLib hiding (lengthAppend)
import PitaDefs (revOnto)
lengthAppend :: forall a. foreach (xs :: [a]) -> foreach (ys :: [a]) -> size (xs ++ ys) :~: plus (size xs) (size ys)
lengthAppend xs ys = case xs of { [] -> Refl; x : xs' -> (case lengthAppend xs' ys of Refl -> Refl) }
lengthReverseOnto :: forall a. foreach (xs :: [a]) -> foreach (acc :: [a]) -> size (revOnto xs acc) :~: plus (size xs) (size acc)
lengthReverseOnto xs acc = case xs of { [] -> Refl; x : xs' -> (case lengthReverseOnto xs' (x : acc) of Refl -> case plusSucc (size xs') (size acc) of Refl -> Refl) }
