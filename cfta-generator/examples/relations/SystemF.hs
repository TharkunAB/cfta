{-# LANGUAGE OverloadedStrings #-}

{- | The System F relations of the kernel of dependent-haskell-core, without
datatypes: HasType, Lookup, WfTy, and Lt of DHCore.Typing, with the
equations of shiftTys, substTy, and instTy of DHCore.Type.
-}
module SystemF (equations, relations, zero, nil) where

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

eq :: Name -> [Pattern] -> Index -> (Name, Equation)
eq f ps r = (f, Equation ps (IndexResult r))

pc :: Name -> [Pattern] -> Pattern
pc = PCon

pv :: Name -> Pattern
pv = PVar

-- | shiftVar, shiftTy, shiftTys, thick, substTy, and instTy of DHCore.Type.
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
        , eq "instTy" [pv "b", pv "t"] (call "substTy" [zero, v "t", v "b"])
        ]

relations :: Map Name Relation
relations =
    Map.fromList
        [
            ( "Lt"
            , Relation
                [Out, In]
                [ Rule "LtZero" [] [zero, suc (v "n")]
                , Rule "LtSucc" [Premise "Lt" [v "x", v "n"]] [suc (v "x"), suc (v "n")]
                ]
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
                [In, Out]
                [ Rule "WfVar" [Premise "Lt" [v "x", v "n"]] [v "n", c "TVar" [v "x"]]
                , Rule "WfArr" [Premise "WfTy" [v "n", v "a"], Premise "WfTy" [v "n", v "b"]] [v "n", c "TArr" [v "a", v "b"]]
                , Rule "WfAll" [Premise "WfTy" [suc (v "n"), v "b"]] [v "n", c "TAll" [v "b"]]
                ]
            )
        ,
            ( "HasType"
            , Relation
                [In, In, Out, Out]
                [ Rule "TyVar" [Premise "Lookup" [v "g", v "x", v "a"]] [v "n", v "g", c "EVar" [v "x"], v "a"]
                , Rule
                    "TyLam"
                    [Premise "WfTy" [v "n", v "a"], Premise "HasType" [v "n", cons (v "a") (v "g"), v "e", v "b"]]
                    [v "n", v "g", c "ELam" [v "a", v "e"], c "TArr" [v "a", v "b"]]
                , Rule
                    "TyApp"
                    [Premise "HasType" [v "n", v "g", v "f", c "TArr" [v "a", v "b"]], Premise "HasType" [v "n", v "g", v "e", v "a"]]
                    [v "n", v "g", c "EApp" [v "f", v "e"], v "b"]
                , Rule
                    "TyTLam"
                    [Premise "HasType" [suc (v "n"), call "shiftTys" [zero, v "g"], v "e", v "b"]]
                    [v "n", v "g", c "ETLam" [v "e"], c "TAll" [v "b"]]
                , Rule
                    "TyTApp"
                    [Premise "HasType" [v "n", v "g", v "e", c "TAll" [v "b"]], Premise "WfTy" [v "n", v "t"]]
                    [v "n", v "g", c "ETApp" [v "e", v "t"], call "instTy" [v "b", v "t"]]
                ]
            )
        ]
