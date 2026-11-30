{-# LANGUAGE OverloadedStrings #-}

{- | A spike: mode-directed enumeration of the derivations of indexed
relations, on the index terms and normal forms of the PiTA
(Data.CFTA.Gen.Synthesis.Dependent).

A relation has a mode for each index: an input is known before the
derivation, and an output comes from it. A rule has premises and a
conclusion, as the constructors of a GADT. The enumeration of (relation,
inputs, size) is memoized: it matches the conclusion's inputs, runs the
premises from left to right (inputs from the bindings, outputs matched into
the bindings, so a repeated variable is a join), and gives the conclusion's
outputs in normal form. The size of a derivation is its number of rules.
-}
module RelGen (closedTerms, Derivation (..), render) where

import Control.Monad (foldM)
import Control.Monad.Trans.State.Strict (State, get, modify', runState)
import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map
import Data.Text (Text)
import qualified Data.Text as Text

import Data.CFTA.Gen.Synthesis.Dependent hiding (Derivation)

data Mode = In | Out deriving (Eq, Show)

data Rule = Rule
    { ruleName :: Name
    , rulePremises :: [(Name, [Index])]
    , ruleConclusion :: [Index]
    }

data Relation = Relation {relationModes :: [Mode], relationRules :: [Rule]}

data Derivation = Derivation Name [Derivation]

type Bindings = Map Name Index

-- * The kernel's System F, without datatypes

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
                , Rule "LtSucc" [("Lt", [v "x", v "n"])] [suc (v "x"), suc (v "n")]
                ]
            )
        ,
            ( "Lookup"
            , Relation
                [In, Out, Out]
                [ Rule "Here" [] [cons (v "x") (v "xs"), zero, v "x"]
                , Rule "There" [("Lookup", [v "xs", v "i", v "x"])] [cons (v "y") (v "xs"), suc (v "i"), v "x"]
                ]
            )
        ,
            ( "WfTy"
            , Relation
                [In, Out]
                [ Rule "WfVar" [("Lt", [v "x", v "n"])] [v "n", c "TVar" [v "x"]]
                , Rule "WfArr" [("WfTy", [v "n", v "a"]), ("WfTy", [v "n", v "b"])] [v "n", c "TArr" [v "a", v "b"]]
                , Rule "WfAll" [("WfTy", [suc (v "n"), v "b"])] [v "n", c "TAll" [v "b"]]
                ]
            )
        ,
            ( "HasType"
            , Relation
                [In, In, Out, Out]
                [ Rule "TyVar" [("Lookup", [v "g", v "x", v "a"])] [v "n", v "g", c "EVar" [v "x"], v "a"]
                , Rule
                    "TyLam"
                    [("WfTy", [v "n", v "a"]), ("HasType", [v "n", cons (v "a") (v "g"), v "e", v "b"])]
                    [v "n", v "g", c "ELam" [v "a", v "e"], c "TArr" [v "a", v "b"]]
                , Rule
                    "TyApp"
                    [("HasType", [v "n", v "g", v "f", c "TArr" [v "a", v "b"]]), ("HasType", [v "n", v "g", v "e", v "a"])]
                    [v "n", v "g", c "EApp" [v "f", v "e"], v "b"]
                , Rule
                    "TyTLam"
                    [("HasType", [suc (v "n"), call "shiftTys" [zero, v "g"], v "e", v "b"])]
                    [v "n", v "g", c "ETLam" [v "e"], c "TAll" [v "b"]]
                , Rule
                    "TyTApp"
                    [("HasType", [v "n", v "g", v "e", c "TAll" [v "b"]]), ("WfTy", [v "n", v "t"])]
                    [v "n", v "g", c "ETApp" [v "e", v "t"], call "instTy" [v "b", v "t"]]
                ]
            )
        ]

-- * The enumeration

ground :: Index -> Bool
ground index = case index of
    IVar _ -> False
    ICall _ _ -> False
    ICon _ arguments -> all ground arguments

-- | The value of an index term under the bindings, in normal form; ground or nothing.
value :: Bindings -> Index -> Maybe Index
value bindings index =
    let result = normalForm equations (substituteIndex bindings index)
     in if ground result then Just result else Nothing

-- | Match a pattern (a variable, a constructor, or a term that the bindings make ground) against a ground value.
match :: Bindings -> Index -> Index -> Maybe Bindings
match bindings pattern target = case pattern of
    IVar name -> case Map.lookup name bindings of
        Just bound -> if bound == target then Just bindings else Nothing
        Nothing -> Just (Map.insert name target bindings)
    ICon name patterns
        | ICon name' targets <- target
        , name == name'
        , length patterns == length targets ->
            foldM (\b (p, t) -> match b p t) bindings (zip patterns targets)
        | otherwise -> Nothing
    ICall _ _ -> do
        computed <- value bindings pattern
        if computed == target then Just bindings else Nothing

type Memo = Map (Name, [Index], Int) [([Index], Derivation)]

-- | The derivations of a relation at some inputs with exactly this size, with their outputs.
derivations' :: Name -> [Index] -> Int -> State Memo [([Index], Derivation)]
derivations' relation inputs size = do
    memo <- get
    case Map.lookup (relation, inputs, size) memo of
        Just found -> pure found
        Nothing -> do
            found <- concat <$> mapM rule (relationRules definition)
            modify' (Map.insert (relation, inputs, size) found)
            pure found
  where
    definition = relations Map.! relation
    modes = relationModes definition
    rule (Rule name premises conclusion) =
        case foldM (\b (p, t) -> match b p t) Map.empty (zip [p | (In, p) <- zip modes conclusion] inputs) of
            Nothing -> pure []
            Just bindings -> do
                chains <- premisesFrom bindings premises (size - 1)
                pure
                    [ (outputs, Derivation name children)
                    | (final, children) <- chains
                    , Just outputs <- [mapM (value final) [p | (Out, p) <- zip modes conclusion]]
                    ]
    premisesFrom bindings [] budget = pure [(bindings, []) | budget == 0]
    premisesFrom bindings ((relation', indices) : rest) budget = do
        let modes' = relationModes (relations Map.! relation')
            inputPatterns = [p | (In, p) <- zip modes' indices]
            outputPatterns = [p | (Out, p) <- zip modes' indices]
        case mapM (value bindings) inputPatterns of
            Nothing -> error ("an input is not known: " <> show (relation', indices))
            Just inputs' ->
                concat
                    <$> sequence
                        [ do
                            found <- derivations' relation' inputs' s
                            concat
                                <$> sequence
                                    [ map (fmap (child :)) <$> premisesFrom bindings' rest (budget - s)
                                    | (outputs, child) <- found
                                    , Just bindings' <- [foldM (\b (p, t) -> match b p t) bindings (zip outputPatterns outputs)]
                                    ]
                        | s <- [1 .. budget - length rest]
                        ]

-- * Output

render :: Derivation -> Text
render (Derivation name []) = name
render (Derivation name children) = name <> " " <> Text.unwords (map wrap children)
  where
    wrap child@(Derivation _ []) = render child
    wrap child = "(" <> render child <> ")"

-- | The closed derivations of HasType Zero [] e a up to a size: the size, the outputs [e, a], and the derivation.
closedTerms :: Int -> [(Int, [Index], Derivation)]
closedTerms maxSize =
    concat
        ( fst
            ( runState
                (mapM (\size -> map (\(outputs, d) -> (size, outputs, d)) <$> derivations' "HasType" [zero, nil] size) [1 .. maxSize])
                Map.empty
            )
        )
