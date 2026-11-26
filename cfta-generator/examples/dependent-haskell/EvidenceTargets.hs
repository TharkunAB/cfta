{-# LANGUAGE AllowAmbiguousTypes, DataKinds, ExperimentalDependentTypes, GADTs, TypeOperators #-}
-- | Hand-written targets for goals of relations and of Vec.
module EvidenceTargets where

import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..), plus)
import Data.Nat.Dependent.Properties (plusZero)
import Data.Type.Equality.Dependent ((:~:) (..))

-- | The order of the naturals, as PLFH's Relations chapter has it.
data LE :: Nat -> Nat -> Type where
    ZleN :: LE 'Zero n
    SleS :: LE m n -> LE ('Succ m) ('Succ n)

-- Constructors at the goal, and a split on a foreach argument.
leRefl :: foreach (n :: Nat) -> LE n n
leRefl n = case n of { Zero -> ZleN; Succ n' -> SleS (leRefl n') }

oneLeTwo :: LE ('Succ 'Zero) ('Succ ('Succ 'Zero))
oneLeTwo = SleS ZleN

-- A match on evidence: the second match has one possible branch.
leTrans :: LE m n -> LE n p -> LE m p
leTrans pmn pnp = case pmn of { ZleN -> ZleN; SleS p -> (case pnp of { SleS q -> SleS (leTrans p q) }) }

-- A foreach split with evidence passed down.
plusMonoR :: foreach (n :: Nat) -> LE p q -> LE (plus n p) (plus n q)
plusMonoR n pq = case n of { Zero -> pq; Succ n' -> SleS (plusMonoR n' pq) }

-- Transport at a goal that is not an equality.
leSelfPlusZero :: foreach (n :: Nat) -> LE n (plus n 'Zero)
leSelfPlusZero n = case plusZero n of Refl -> leRefl n

-- Vectors indexed by dependent-base's naturals.
data Vec a (n :: Nat) where
    VNil :: Vec a 'Zero
    VCons :: a -> Vec a n -> Vec a ('Succ n)

vappend :: Vec a m -> Vec a n -> Vec a (plus m n)
vappend xs ys = case xs of { VNil -> ys; VCons x xs' -> VCons x (vappend xs' ys) }

replicateV :: foreach (n :: Nat) -> a -> Vec a n
replicateV n x = case n of { Zero -> VNil; Succ n' -> VCons x (replicateV n' x) }

twoOf :: a -> Vec a ('Succ ('Succ 'Zero))
twoOf x = VCons x (VCons x VNil)

-- An argument that only an argument type determines: m of vappend.
consViaAppend :: a -> Vec a n -> Vec a ('Succ n)
consViaAppend x ys = vappend (VCons x VNil) ys

-- Transport of a Vec.
vecPlusZero :: foreach (n :: Nat) -> Vec a n -> Vec a (plus n 'Zero)
vecPlusZero n v = case plusZero n of Refl -> v
