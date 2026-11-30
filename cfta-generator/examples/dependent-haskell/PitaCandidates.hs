{-# LANGUAGE AllowAmbiguousTypes, DataKinds, DependentTypes, GADTs, TypeOperators #-}
-- | The first candidates of cfta-proof-search, as the bodies of their clauses.
module PitaCandidates where

import Data.List.Dependent (size, zip, (++))
import Data.List.Dependent.Properties (lengthZip)
import Data.Nat.Dependent (Nat (..), minSize, plus)
import Data.Nat.Dependent.Properties (plusComm, plusSucc, plusZero)
import Data.Type.Equality.Dependent ((:~:) (..))
import PitaDefs (revOnto (..))
import GHC.Types (List)

zipLaw :: forall a b. foreach (xs :: List a) -> foreach (ys :: List b)
       -> size (zip xs ys) :~: minSize (size xs) (size ys)
zipLaw xs ys = lengthZip xs ys

plusZeroAt :: foreach (k :: Nat) -> plus k 'Zero :~: k
plusZeroAt k = plusZero k

plusZero' :: foreach (m :: Nat) -> plus m 'Zero :~: m
plusZero' Zero = Refl
plusZero' (Succ m) = case plusZero' m of Refl -> Refl

plusComm' :: foreach (m :: Nat) -> foreach (n :: Nat) -> plus m n :~: plus n m
plusComm' m Zero = plusZero m
plusComm' m (Succ k) = case plusSucc m k of Refl -> case plusComm' m k of Refl -> Refl

lengthAppend' :: forall a. foreach (xs :: List a) -> foreach (ys :: List a)
              -> size (xs ++ ys) :~: plus (size xs) (size ys)
lengthAppend' [] _ = Refl
lengthAppend' (_ : xs) ys = case lengthAppend' xs ys of Refl -> Refl

plusAssoc :: foreach (m :: Nat) -> foreach (n :: Nat) -> foreach (p :: Nat)
          -> plus (plus m n) p :~: plus m (plus n p)
plusAssoc Zero _ _ = Refl
plusAssoc (Succ m) n p = case plusAssoc m n p of Refl -> Refl

lengthReverseOnto :: forall a. foreach (xs :: List a) -> foreach (acc :: List a)
                  -> size (revOnto xs acc) :~: plus (size xs) (size acc)
lengthReverseOnto [] _ = Refl
lengthReverseOnto (x : xs) acc =
    case lengthReverseOnto xs (x : acc) of Refl -> case plusSucc (size xs) (size acc) of Refl -> Refl

plusRearrange :: foreach (m :: Nat) -> foreach (n :: Nat) -> foreach (p :: Nat) -> foreach (q :: Nat)
              -> plus (plus m n) (plus p q) :~: plus (plus m (plus n p)) q
plusRearrange m n p q = case plusAssoc (plus m n) p q of Refl -> case plusAssoc m n p of Refl -> Refl

succOf :: forall (a :: Nat) (b :: Nat) (c :: Nat). plus a b :~: c -> 'Succ (plus a b) :~: 'Succ c
succOf h = case h of Refl -> Refl

-- The commutativity lemma from dependent-base, used as a lemma.
commAt :: foreach (m :: Nat) -> foreach (n :: Nat) -> plus m n :~: plus n m
commAt m n = plusComm m n

dropZero :: foreach (m :: Nat) -> foreach (n :: Nat) -> plus (plus m 'Zero) n :~: plus m n
dropZero m _ = case plusZero m of Refl -> Refl
