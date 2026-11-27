{-# LANGUAGE AllowAmbiguousTypes, DataKinds, DependentTypes, GADTs, TypeOperators #-}
{-# OPTIONS_GHC -fplugin=Data.CFTA.GHC.Dependent #-}
-- | A hole whose case chains GHC rejects: Refl is not in scope, so that only
-- the term form of a candidate typechecks. The cong in scope takes its
-- function as a type argument. (With Refl in scope, GHC's own
-- hole fits loop on this goal on compiler ce90ccbe2e: entry 7 of the fork's
-- pita-notes.md.)
module PiTANoRefl where

import Data.Type.Equality (sym)
import Data.Nat.Dependent (Nat (..), plus)
import Data.Type.Equality.Dependent (trans, (:~:))
import ListDefs (foldr)
import SplitPlusAssoc (plusAssoc)
import TypeCong (cong)
import Prelude ()
import GHC.Types (List)

-- The step case of PLFH's foldrPlusSeed, with the induction hypothesis as an argument.
foldrPlusSeedStep ::
    foreach (x :: Nat) -> foreach (xs :: List Nat) -> foreach (z :: Nat) ->
    foldr plus z xs :~: plus (foldr plus 'Zero xs) z ->
    foldr plus z (x : xs) :~: plus (foldr plus 'Zero (x : xs)) z
foldrPlusSeedStep x xs z ih = _
