{-# LANGUAGE OverloadedStrings #-}

{- | The typing relations of the System F kernel of dependent-haskell-core
(DHCore.Typing) as relations of "Data.CFTA.Gen.Dependent.Relation": HasType,
ArgsOk, AltsOk, WfTy, WfArgs, Lookup, and Lt, with the equations of the
functions of DHCore.Type that their indices call. The signature is an input,
so a run fixes the datatypes.
-}
module Kernel (equations, relations, zero, nil, list, baseSignature) where

import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map

import Data.CFTA.Gen.Dependent.Index (Equation (..), Equations, Index (..), Name, Pattern (..), Result (..))
import Data.CFTA.Gen.Dependent.Relation

v :: Name -> Index
v = IVar

c :: Name -> [Index] -> Index
c = ICon

call :: Name -> [Index] -> Index
call = ICall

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

eq :: Name -> [Pattern] -> Index -> (Name, Equation)
eq f ps r = (f, Equation ps (IndexResult r))

pc :: Name -> [Pattern] -> Pattern
pc = PCon

pv :: Name -> Pattern
pv = PVar

-- | The functions of DHCore.Type that the indices of the rules call.
equations :: Equations
equations =
    Map.fromListWith (flip (<>)) . map (fmap pure) $
        [ eq "shiftVar" [pc "Zero" [], pv "x"] (suc (v "x"))
        , eq "shiftVar" [pc "Succ" [PWild], pc "Zero" []] zero
        , eq "shiftVar" [pc "Succ" [pv "c"], pc "Succ" [pv "x"]] (suc (call "shiftVar" [v "c", v "x"]))
        , eq "shiftTy" [pv "c", pc "TVar" [pv "x"]] (c "TVar" [call "shiftVar" [v "c", v "x"]])
        , eq
            "shiftTy"
            [pv "c", pc "TArr" [pv "a", pv "b"]]
            (c "TArr" [call "shiftTy" [v "c", v "a"], call "shiftTy" [v "c", v "b"]])
        , eq "shiftTy" [pv "c", pc "TAll" [pv "b"]] (c "TAll" [call "shiftTy" [suc (v "c"), v "b"]])
        , eq "shiftTy" [pv "c", pc "TCon" [pv "d", pv "ts"]] (c "TCon" [v "d", call "shiftTys" [v "c", v "ts"]])
        , eq "shiftTys" [PWild, pc "[]" []] nil
        , eq
            "shiftTys"
            [pv "c", pc ":" [pv "t", pv "ts"]]
            (cons (call "shiftTy" [v "c", v "t"]) (call "shiftTys" [v "c", v "ts"]))
        , eq "thick" [pc "Zero" [], pc "Zero" []] (c "Nothing" [])
        , eq "thick" [pc "Zero" [], pc "Succ" [pv "x"]] (c "Just" [v "x"])
        , eq "thick" [pc "Succ" [PWild], pc "Zero" []] (c "Just" [zero])
        , eq "thick" [pc "Succ" [pv "c"], pc "Succ" [pv "x"]] (call "thickSucc" [call "thick" [v "c", v "x"]])
        , eq "thickSucc" [pc "Nothing" []] (c "Nothing" [])
        , eq "thickSucc" [pc "Just" [pv "y"]] (c "Just" [suc (v "y")])
        , eq "substVar" [pv "s", pc "Nothing" []] (v "s")
        , eq "substVar" [PWild, pc "Just" [pv "y"]] (c "TVar" [v "y"])
        , eq "substTy" [pv "c", pv "s", pc "TVar" [pv "x"]] (call "substVar" [v "s", call "thick" [v "c", v "x"]])
        , eq
            "substTy"
            [pv "c", pv "s", pc "TArr" [pv "a", pv "b"]]
            (c "TArr" [call "substTy" [v "c", v "s", v "a"], call "substTy" [v "c", v "s", v "b"]])
        , eq
            "substTy"
            [pv "c", pv "s", pc "TAll" [pv "b"]]
            (c "TAll" [call "substTy" [suc (v "c"), call "shiftTy" [zero, v "s"], v "b"]])
        , eq "substTy" [pv "c", pv "s", pc "TCon" [pv "d", pv "ts"]] (c "TCon" [v "d", call "substTys" [v "c", v "s", v "ts"]])
        , eq "substTys" [PWild, PWild, pc "[]" []] nil
        , eq
            "substTys"
            [pv "c", pv "s", pc ":" [pv "t", pv "ts"]]
            (cons (call "substTy" [v "c", v "s", v "t"]) (call "substTys" [v "c", v "s", v "ts"]))
        , eq "instTy" [pv "b", pv "t"] (call "substTy" [zero, v "t", v "b"])
        , eq "nthTy" [pc "[]" [], pv "x"] (c "TVar" [v "x"])
        , eq "nthTy" [pc ":" [pv "t", PWild], pc "Zero" []] (v "t")
        , eq "nthTy" [pc ":" [PWild, pv "ts"], pc "Succ" [pv "x"]] (call "nthTy" [v "ts", v "x"])
        , eq "substParams" [pv "ts", pc "TVar" [pv "x"]] (call "nthTy" [v "ts", v "x"])
        , eq
            "substParams"
            [pv "ts", pc "TArr" [pv "a", pv "b"]]
            (c "TArr" [call "substParams" [v "ts", v "a"], call "substParams" [v "ts", v "b"]])
        , eq
            "substParams"
            [pv "ts", pc "TAll" [pv "b"]]
            (c "TAll" [call "substParams" [cons (c "TVar" [zero]) (call "shiftTys" [zero, v "ts"]), v "b"]])
        , eq "substParams" [pv "ts", pc "TCon" [pv "d", pv "us"]] (c "TCon" [v "d", call "substParamsList" [v "ts", v "us"]])
        , eq "substParamsList" [PWild, pc "[]" []] nil
        , eq
            "substParamsList"
            [pv "ts", pc ":" [pv "u", pv "us"]]
            (cons (call "substParams" [v "ts", v "u"]) (call "substParamsList" [v "ts", v "us"]))
        , eq "arrows" [pc "[]" [], pv "r"] (v "r")
        , eq "arrows" [pc ":" [pv "f", pv "fs"], pv "r"] (c "TArr" [v "f", call "arrows" [v "fs", v "r"]])
        ]

{- | The rules of DHCore.Typing. The modes make the signature, the type
scope, and the context inputs.

Reducible is HasType with only the rules whose term is not a value: an
application, a type application, a case, a let, or a fix. Its premises are
HasType. A closed term of Reducible takes a step, so the derivations of
Reducible reach the step cases of progress and preservation.
-}
relations :: Map Name Relation
relations = Map.insert "Reducible" reducible typing
  where
    reducible = case Map.lookup "HasType" typing of
        Just (Relation modes rules) -> Relation modes [rule | rule <- rules, ruleName rule `elem` ["TyApp", "TyTApp", "TyCase", "TyLet", "TyFix"]]
        Nothing -> Relation [] []

typing :: Map Name Relation
typing =
    Map.fromList
        [
            ( "Lt"
            , Relation
                [Out, In]
                [Rule "LtZero" [] [zero, suc (v "n")], Rule "LtSucc" [Premise "Lt" [v "x", v "n"]] [suc (v "x"), suc (v "n")]]
            )
        ,
            ( "Lookup"
            , Relation
                [In, Out, Out]
                [ Rule "Here" [] [cons (v "x") (v "xs"), zero, v "x"]
                , Rule "There" [Premise "Lookup" [v "xs", v "i", v "x"]] [cons (v "y") (v "xs"), suc (v "i"), v "x"]
                ]
            )
        ,
            ( "WfTy"
            , Relation
                [In, In, Out]
                [ Rule "WfVar" [Premise "Lt" [v "x", v "n"]] [v "sig", v "n", c "TVar" [v "x"]]
                , Rule
                    "WfArr"
                    [Premise "WfTy" [v "sig", v "n", v "a"], Premise "WfTy" [v "sig", v "n", v "b"]]
                    [v "sig", v "n", c "TArr" [v "a", v "b"]]
                , Rule "WfAll" [Premise "WfTy" [v "sig", suc (v "n"), v "b"]] [v "sig", v "n", c "TAll" [v "b"]]
                , Rule
                    "WfCon"
                    [Premise "Lookup" [v "sig", v "d", c "MkDecl" [v "k", v "cs"]], Premise "WfArgs" [v "sig", v "n", v "ts", v "k"]]
                    [v "sig", v "n", c "TCon" [v "d", v "ts"]]
                ]
            )
        ,
            ( "WfArgs"
            , Relation
                [In, In, Out, In]
                [ Rule "WfNil" [] [v "sig", v "n", nil, zero]
                , Rule
                    "WfCons"
                    [Premise "WfTy" [v "sig", v "n", v "t"], Premise "WfArgs" [v "sig", v "n", v "ts", v "k"]]
                    [v "sig", v "n", cons (v "t") (v "ts"), suc (v "k")]
                ]
            )
        ,
            ( "HasType"
            , Relation
                [In, In, In, Out, Out]
                [ Rule "TyVar" [Premise "Lookup" [v "g", v "x", v "a"]] [v "sig", v "n", v "g", c "EVar" [v "x"], v "a"]
                , Rule
                    "TyLam"
                    [Premise "WfTy" [v "sig", v "n", v "a"], Premise "HasType" [v "sig", v "n", cons (v "a") (v "g"), v "e", v "b"]]
                    [v "sig", v "n", v "g", c "ELam" [v "a", v "e"], c "TArr" [v "a", v "b"]]
                , Rule
                    "TyApp"
                    [ Premise "HasType" [v "sig", v "n", v "g", v "f", c "TArr" [v "a", v "b"]]
                    , Premise "HasType" [v "sig", v "n", v "g", v "e", v "a"]
                    ]
                    [v "sig", v "n", v "g", c "EApp" [v "f", v "e"], v "b"]
                , Rule
                    "TyTLam"
                    [Premise "HasType" [v "sig", suc (v "n"), call "shiftTys" [zero, v "g"], v "e", v "b"]]
                    [v "sig", v "n", v "g", c "ETLam" [v "e"], c "TAll" [v "b"]]
                , Rule
                    "TyTApp"
                    [Premise "HasType" [v "sig", v "n", v "g", v "e", c "TAll" [v "b"]], Premise "WfTy" [v "sig", v "n", v "t"]]
                    [v "sig", v "n", v "g", c "ETApp" [v "e", v "t"], call "instTy" [v "b", v "t"]]
                , Rule
                    "TyCon"
                    [ Premise "Lookup" [v "sig", v "d", c "MkDecl" [v "k", v "cs"]]
                    , Premise "Lookup" [v "cs", v "i", v "fs"]
                    , Premise "WfArgs" [v "sig", v "n", v "ts", v "k"]
                    , Premise "ArgsOk" [v "sig", v "n", v "g", v "es", call "substParamsList" [v "ts", v "fs"]]
                    ]
                    [v "sig", v "n", v "g", c "ECon" [v "d", v "i", v "ts", v "es"], c "TCon" [v "d", v "ts"]]
                , Rule
                    "TyCase"
                    [ Premise "HasType" [v "sig", v "n", v "g", v "e", c "TCon" [v "d", v "ts"]]
                    , Premise "Lookup" [v "sig", v "d", c "MkDecl" [v "k", v "cs"]]
                    , Premise "WfArgs" [v "sig", v "n", v "ts", v "k"]
                    , Premise "WfTy" [v "sig", v "n", v "r"]
                    , Premise "AltsOk" [v "sig", v "n", v "g", v "alts", v "cs", v "ts", v "r"]
                    ]
                    [v "sig", v "n", v "g", c "ECase" [v "e", v "r", v "alts"], v "r"]
                , Rule
                    "TyLet"
                    [ Premise "WfTy" [v "sig", v "n", v "a"]
                    , Premise "HasType" [v "sig", v "n", v "g", v "e", v "a"]
                    , Premise "HasType" [v "sig", v "n", cons (v "a") (v "g"), v "b", v "r"]
                    ]
                    [v "sig", v "n", v "g", c "ELet" [v "a", v "e", v "b"], v "r"]
                , Rule
                    "TyFix"
                    [Premise "WfTy" [v "sig", v "n", v "a"], Premise "HasType" [v "sig", v "n", cons (v "a") (v "g"), v "e", v "a"]]
                    [v "sig", v "n", v "g", c "EFix" [v "a", v "e"], v "a"]
                ]
            )
        ,
            ( "ArgsOk"
            , Relation
                [In, In, In, Out, In]
                [ Rule "ArgsNil" [] [v "sig", v "n", v "g", nil, nil]
                , Rule
                    "ArgsCons"
                    [Premise "HasType" [v "sig", v "n", v "g", v "e", v "t"], Premise "ArgsOk" [v "sig", v "n", v "g", v "es", v "ts"]]
                    [v "sig", v "n", v "g", cons (v "e") (v "es"), cons (v "t") (v "ts")]
                ]
            )
        ,
            ( "AltsOk"
            , Relation
                [In, In, In, Out, In, In, In]
                [ Rule "AltsNil" [] [v "sig", v "n", v "g", nil, nil, v "ts", v "r"]
                , Rule
                    "AltsCons"
                    [ Premise "HasType" [v "sig", v "n", v "g", v "alt", call "arrows" [call "substParamsList" [v "ts", v "fs"], v "r"]]
                    , Premise "AltsOk" [v "sig", v "n", v "g", v "alts", v "cs", v "ts", v "r"]
                    ]
                    [v "sig", v "n", v "g", cons (v "alt") (v "alts"), cons (v "fs") (v "cs"), v "ts", v "r"]
                ]
            )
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
