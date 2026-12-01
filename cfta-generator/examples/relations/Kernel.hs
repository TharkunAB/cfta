{-# LANGUAGE OverloadedStrings #-}

{- | The modes of the typing relations of the System F kernel of
dependent-haskell-core (DHCore.Typing): HasType, ArgsOk, AltsOk, WfTy,
WfArgs, Lookup, and Lt. Data.CFTA.GHC.Relations reads their rules and the
equations of DHCore.Type from GHC (see bridge.sh). The signature is an
input, so a run fixes the datatypes.
-}
module Kernel (withModes, zero, nil, list, baseSignature) where

import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map

import Data.CFTA.Gen.Dependent.Index (Index (..), Name)
import Data.CFTA.Gen.Dependent.Relation

c :: Name -> [Index] -> Index
c = ICon

zero, nil :: Index
zero = c "Zero" []
nil = c "[]" []

suc :: Index -> Index
suc n = c "Succ" [n]

cons :: Index -> Index -> Index
cons x xs = c ":" [x, xs]

-- | A list as an index term.
list :: [Index] -> Index
list = foldr cons nil

{- | The relations of the rules of DHCore.Typing, with modes that make the
signature, the type scope, and the context inputs.

Reducible is HasType with only the rules whose term is not a value: an
application, a type application, a case, a let, or a fix. Its premises are
HasType. A closed term of Reducible takes a step, so the derivations of
Reducible reach the step cases of progress and preservation.
-}
withModes :: Map Name [Rule] -> Relations
withModes rules = Map.insert "Reducible" reducible typing
  where
    typing = Map.intersectionWith Relation modes rules
    reducible = case Map.lookup "HasType" typing of
        Just (Relation hasType hasTypeRules) ->
            Relation hasType [rule | rule <- hasTypeRules, ruleName rule `elem` ["TyApp", "TyTApp", "TyCase", "TyLet", "TyFix"]]
        Nothing -> Relation [] []

-- | The mode of each index of each relation. See 'withModes'.
modes :: Map Name [Mode]
modes =
    Map.fromList
        [ ("Lt", [Out, In])
        , ("Lookup", [In, Out, Out])
        , ("WfTy", [In, In, Out])
        , ("WfArgs", [In, In, Out, In])
        , ("HasType", [In, In, In, Out, Out])
        , ("ArgsOk", [In, In, In, Out, In])
        , ("AltsOk", [In, In, In, Out, In, In, In])
        ]

{- | The signature sigBase of the kernel's tests: Bool, Nat (whose second
constructor has a Nat field), and List a.
-}
baseSignature :: Index
baseSignature =
    list
        [ c "MkDecl" [zero, list [nil, nil]]
        , c "MkDecl" [zero, list [nil, list [c "TCon" [suc zero, nil]]]]
        , c "MkDecl" [suc zero, list [nil, list [c "TVar" [zero], c "TCon" [suc (suc zero), list [c "TVar" [zero]]]]]]
        ]
