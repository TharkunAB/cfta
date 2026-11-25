{-# LANGUAGE OverloadedStrings #-}

{- | Proof search for equality goals with dependent types.

The holes come from the proofs of HaskLib and PLFH, the book of the
Dependent Haskell fork of GHC. For each hole, the search lists its first
candidates, smallest first. An independent check computes the equation that
each derivation proves, and the example fails when it is not the goal.
-}
module Main (main) where

import Control.Monad (forM_, unless)
import qualified Data.Map.Strict as Map
import Data.Maybe (listToMaybe)
import Data.Text (Text)
import qualified Data.Text as Text
import qualified Data.Text.IO as Text
import System.Exit (exitFailure)
import System.IO (BufferMode (LineBuffering), hSetBuffering, stdout)

import Data.CFTA.Gen.Synthesis.Dependent
import Data.CFTA.Term (Term (Node))

-- Index terms

zero :: Index
zero = ICon "Zero" []

suc :: Index -> Index
suc n = ICon "Succ" [n]

nil :: Index
nil = ICon "[]" []

cons :: Index -> Index -> Index
cons x xs = ICon ":" [x, xs]

var :: Name -> Index
var = IVar

call :: Name -> [Index] -> Index
call = ICall

plus, append, reverseOnto, zipList, minSize :: Index -> Index -> Index
plus m n = call "plus" [m, n]
append xs ys = call "++" [xs, ys]
reverseOnto xs acc = call "reverseOnto" [xs, acc]
zipList xs ys = call "zip" [xs, ys]
minSize m n = call "minSize" [m, n]

size :: Index -> Index
size xs = call "size" [xs]

(=~) :: Index -> Index -> Type
left =~ right = TCon ":~:" [TIndex left, TIndex right]

nat, list :: Type
nat = TCon "Nat" []
list = TCon "[]" [TVar "a"]

-- The definitions of HaskLib and PLFH, as the fork's source tables have them.
equations :: Equations
equations =
    Map.fromList
        [
            ( "plus"
            ,
                [ Equation [PCon "Zero" [], PVar "n"] (var "n")
                , Equation [PCon "Succ" [PVar "m"], PVar "n"] (suc (plus (var "m") (var "n")))
                ]
            )
        , ("size", [Equation [PCon "[]" []] zero, Equation [PCon ":" [PWild, PVar "xs"]] (suc (size (var "xs")))])
        ,
            ( "zip"
            ,
                [ Equation [PCon "[]" [], PWild] nil
                , Equation [PWild, PCon "[]" []] nil
                , Equation
                    [PCon ":" [PVar "x", PVar "xs"], PCon ":" [PVar "y", PVar "ys"]]
                    (cons (ICon "(,)" [var "x", var "y"]) (zipList (var "xs") (var "ys")))
                ]
            )
        ,
            ( "minSize"
            ,
                [ Equation [PCon "Zero" [], PWild] zero
                , Equation [PWild, PCon "Zero" []] zero
                , Equation [PCon "Succ" [PVar "m"], PCon "Succ" [PVar "n"]] (suc (minSize (var "m") (var "n")))
                ]
            )
        ,
            ( "++"
            ,
                [ Equation [PCon "[]" [], PVar "ys"] (var "ys")
                , Equation [PCon ":" [PVar "x", PVar "xs"], PVar "ys"] (cons (var "x") (append (var "xs") (var "ys")))
                ]
            )
        ,
            ( "reverseOnto"
            ,
                [ Equation [PCon "[]" [], PVar "acc"] (var "acc")
                , Equation [PCon ":" [PVar "x", PVar "xs"], PVar "acc"] (reverseOnto (var "xs") (cons (var "x") (var "acc")))
                ]
            )
        ]

-- | The types of the constructors and the functions.
schemes :: Map.Map Name Scheme
schemes =
    Map.fromList
        [ ("Zero", Scheme [] [] nat)
        , ("Succ", Scheme [] [nat] nat)
        , ("[]", Scheme ["a"] [] list)
        , (":", Scheme ["a"] [TVar "a", list] list)
        , ("(,)", Scheme ["a", "b"] [TVar "a", TVar "b"] (TCon "(,)" [TVar "a", TVar "b"]))
        , ("plus", Scheme [] [nat, nat] nat)
        , ("minSize", Scheme [] [nat, nat] nat)
        , ("size", Scheme ["a"] [list] nat)
        , ("zip", Scheme ["a", "b"] [list, TCon "[]" [TVar "b"]] (TCon "[]" [TCon "(,)" [TVar "a", TVar "b"]]))
        , ("++", Scheme ["a"] [list, list] list)
        , ("reverseOnto", Scheme ["a"] [list, list] list)
        ]

-- | Variables of type Nat.
nats :: [Name] -> [(Name, Type)]
nats names = [(name, nat) | name <- names]

-- | A lemma with dependent parameters of the given types.
lemma :: Name -> [(Name, Type)] -> Type -> Component
lemma name parameters = Component name ["a", "b"] [Foreach parameter typ | (parameter, typ) <- parameters]

plusZero, plusSucc, plusComm, plusAssoc, lengthZip, lengthAppend, lengthReverseOnto :: Component
plusZero = lemma "plusZero" [("m", nat)] (plus (var "m") zero =~ var "m")
plusSucc = lemma "plusSucc" [("m", nat), ("n", nat)] (plus (var "m") (suc (var "n")) =~ suc (plus (var "m") (var "n")))
plusComm = lemma "plusComm" [("m", nat), ("n", nat)] (plus (var "m") (var "n") =~ plus (var "n") (var "m"))
plusAssoc =
    lemma
        "plusAssoc"
        [("m", nat), ("n", nat), ("p", nat)]
        (plus (plus (var "m") (var "n")) (var "p") =~ plus (var "m") (plus (var "n") (var "p")))
lengthZip =
    lemma
        "lengthZip"
        [("xs", list), ("ys", TCon "[]" [TVar "b"])]
        (size (zipList (var "xs") (var "ys")) =~ minSize (size (var "xs")) (size (var "ys")))
lengthAppend =
    lemma
        "lengthAppend"
        [("xs", list), ("ys", list)]
        (size (append (var "xs") (var "ys")) =~ plus (size (var "xs")) (size (var "ys")))
lengthReverseOnto =
    lemma
        "lengthReverseOnto"
        [("xs", list), ("acc", list)]
        (size (reverseOnto (var "xs") (var "acc")) =~ plus (size (var "xs")) (size (var "acc")))

-- | A hole: its name, its problem, and a fit that the search must find.
data Hole = Hole Text Problem Text

-- | A hole in a clause of a definition, with the clause's dependent arguments.
inClause :: Component -> [Index] -> [(Name, Type)] -> [Component] -> Text -> Hole
inClause definition arguments scope lemmas expected =
    Hole (renderClause definition arguments) problem expected
  where
    parameters = [name | Foreach name _ <- componentParameters definition]
    goal = substituteType (Substitution (Map.fromList (zip parameters arguments)) Map.empty) (componentResult definition)
    problem = Problem equations schemes (Map.fromList scope) lemmas [] (Just (Induction definition arguments)) goal

-- | A hole outside an induction, with hypotheses in scope.
outside :: Text -> [(Name, Type)] -> [Component] -> [(Name, Type)] -> Type -> Text -> Hole
outside name scope lemmas hypotheses goal = Hole name (Problem equations schemes (Map.fromList scope) lemmas hypotheses Nothing goal)

renderClause :: Component -> [Index] -> Text
renderClause definition arguments = Text.unwords (componentName definition : map render arguments) <> " = _"
  where
    render argument = case argument of
        IVar name -> name
        ICon name [] -> name
        _ -> "(" <> renderIndex argument <> ")"

holes :: [Hole]
holes =
    [ outside
        "zipLaw xs ys = _"
        [("xs", list), ("ys", TCon "[]" [TVar "b"])]
        [lengthZip, lengthAppend, plusZero]
        []
        (size (zipList (var "xs") (var "ys")) =~ minSize (size (var "xs")) (size (var "ys")))
        "lengthZip xs ys"
    , outside "plusZeroAt k = _" (nats ["k"]) [plusZero, plusSucc] [] (plus (var "k") zero =~ var "k") "plusZero k"
    , inClause plusZero [zero] [] [] "Refl"
    , inClause plusZero [suc (var "m")] (nats ["m"]) [] "case plusZero m of Refl -> Refl"
    , inClause plusComm [var "m", zero] (nats ["m"]) [plusZero, plusSucc] "plusZero m"
    , inClause
        plusComm
        [var "m", suc (var "k")]
        (nats ["m", "k"])
        [plusZero, plusSucc]
        "case plusSucc m k of Refl -> case plusComm m k of Refl -> Refl"
    , inClause
        lengthAppend
        [cons (var "x") (var "xs"), var "ys"]
        [("x", TVar "a"), ("xs", list), ("ys", list)]
        [plusZero, plusSucc]
        "case lengthAppend xs ys of Refl -> Refl"
    , inClause
        plusAssoc
        [suc (var "m"), var "n", var "p"]
        (nats ["m", "n", "p"])
        [plusZero, plusSucc, plusComm]
        "case plusAssoc m n p of Refl -> Refl"
    , inClause
        lengthReverseOnto
        [cons (var "x") (var "xs"), var "acc"]
        [("x", TVar "a"), ("xs", list), ("acc", list)]
        [plusZero, plusSucc]
        "case lengthReverseOnto xs (x : acc) of Refl -> case plusSucc (size xs) (size acc) of Refl -> Refl"
    , outside
        "plusRearrange m n p q = _"
        (nats ["m", "n", "p", "q"])
        [plusAssoc]
        []
        (plus (plus (var "m") (var "n")) (plus (var "p") (var "q")) =~ plus (plus (var "m") (plus (var "n") (var "p"))) (var "q"))
        ""
    , outside
        "succOf h = _"
        (nats ["a", "b", "c"])
        []
        [("h", plus (var "a") (var "b") =~ var "c")]
        (suc (plus (var "a") (var "b")) =~ suc (var "c"))
        "case h of Refl -> Refl"
    ]

-- | A goal without a proof from the lemmas: the search must end without a candidate.
unprovable :: Hole
unprovable = outside "plusLeft m n = _" (nats ["m", "n"]) [plusZero, plusSucc] [] (plus (var "m") (var "n") =~ var "m") ""

{- | The equation that a derivation proves, by a check that does not use the
automaton: the uses are looked up again, and Trans and Cong are checked
against their children.
-}
proves :: Problem -> Derivation -> (Index, Index) -> Bool
proves problem derivation (left, right) = case derivation of
    Node Refl [] -> left == right
    Node Trans [first, second] -> any (\middle -> proves problem first (left, middle) && proves problem second (middle, right)) (middlesOf first)
    Node (Cong source positions) children ->
        source == left
            && length positions == length children
            && case (left, right) of
                (ICon c ls, ICon c' rs) -> c == c' && congruent ls rs positions children
                (ICall f ls, ICall f' rs) -> f == f' && congruent ls rs positions children
                _ -> False
    Node (Use _ name arguments direction) _ -> case lookupRule name of
        Just (parameters, conclusion) ->
            let bindings = Map.fromList (zip parameters arguments)
                normal side = normalForm (problemEquations problem) (substituteIndex bindings side)
                (l, r) = conclusion
                (l', r') = (normal l, normal r)
             in case direction of
                    Forward -> (l', r') == (left, right)
                    Backward -> (r', l') == (left, right)
        Nothing -> False
    _ -> False
  where
    congruent ls rs positions children =
        length ls == length rs
            && and [l == r | (i, l, r) <- zip3 [0 :: Int ..] ls rs, i `notElem` positions]
            && and [proves problem child (ls !! i, rs !! i) | (i, child) <- zip positions children]
    -- The middle of a Trans is the right side of its first child.
    middlesOf first = case first of
        Node (Use _ name arguments direction) _ -> case lookupRule name of
            Just (parameters, (l, r)) ->
                let normal side = normalForm (problemEquations problem) (substituteIndex (Map.fromList (zip parameters arguments)) side)
                 in [if direction == Forward then normal r else normal l]
            Nothing -> []
        Node (Cong source positions) children -> case source of
            ICon c ls -> [ICon c (replaceAt ls positions children)]
            ICall f ls -> [ICall f (replaceAt ls positions children)]
            _ -> []
        Node Trans [_, second] -> middlesOf second
        _ -> []
    replaceAt ls positions children =
        [ maybe l (\child -> case middlesOf child of [m] -> m; _ -> l) (lookup i (zip positions children))
        | (i, l) <- zip [0 :: Int ..] ls
        ]
    lookupRule name =
        case [ c
             | c <- problemLemmas problem <> maybe [] (pure . inductionComponent) (problemInduction problem)
             , componentName c == name
             ] of
            c : _ -> do
                sides <- sidesOf (componentResult c)
                pure ([p | Foreach p _ <- componentParameters c], sides)
            [] -> do
                typ <- lookup name (problemHypotheses problem)
                sides <- sidesOf typ
                pure ([], sides)
    sidesOf typ = case typ of
        TCon ":~:" [TIndex l, TIndex r] -> Just (l, r)
        _ -> Nothing

main :: IO ()
main = do
    hSetBuffering stdout LineBuffering
    failures <- fmap concat . mapM run $ holes
    let Hole name problem _ = unprovable
        found = take 1 (candidates defaultLimits problem)
    Text.putStrLn name
    Text.putStrLn ("    " <> maybe "no candidate, as expected" ("UNEXPECTED: " <>) (listToMaybe found))
    unless (null found && null failures) $ do
        mapM_ Text.putStrLn failures
        exitFailure
  where
    run (Hole name problem expected) = do
        let goal = case problemGoal problem of
                TCon ":~:" [TIndex l, TIndex r] -> (normalForm equations l, normalForm equations r)
                _ -> error "not an equality"
            unsound = [renderDerivation d | d <- take 30 (derivations defaultLimits problem), not (proves problem d goal)]
            texts = take 3 (candidates defaultLimits problem)
        Text.putStrLn name
        forM_ texts $ \text -> Text.putStrLn ("    " <> text)
        pure $
            [name <> ": unsound derivation " <> text | text <- unsound]
                <> [name <> ": the first candidate is not " <> expected | expected /= "", take 1 texts /= [expected]]
                <> [name <> ": no candidate" | null texts]
