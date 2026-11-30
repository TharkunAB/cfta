{-# LANGUAGE OverloadedStrings #-}

{- | Proof search for equality goals with dependent types.

The holes come from the proofs of HaskLib and PLFH, the book of the
Dependent Haskell fork of GHC. For each hole, the search lists its first
candidates, smallest first. An independent check computes the equation that
each derivation proves, and the example fails when it is not the goal.
-}
module Main (main) where

import Control.Applicative ((<|>))
import Control.Exception (evaluate)
import Control.Monad (foldM, forM_, unless, when)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import Data.Text (Text)
import qualified Data.Text as Text
import qualified Data.Text.IO as Text
import GHC.Clock (getMonotonicTime)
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

-- An equation whose result is an index term.
equation :: [Pattern] -> Index -> Equation
equation patterns = Equation patterns . IndexResult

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
                [ equation [PCon "Zero" [], PVar "n"] (var "n")
                , equation [PCon "Succ" [PVar "m"], PVar "n"] (suc (plus (var "m") (var "n")))
                ]
            )
        , ("size", [equation [PCon "[]" []] zero, equation [PCon ":" [PWild, PVar "xs"]] (suc (size (var "xs")))])
        ,
            ( "zip"
            ,
                [ equation [PCon "[]" [], PWild] nil
                , equation [PWild, PCon "[]" []] nil
                , equation
                    [PCon ":" [PVar "x", PVar "xs"], PCon ":" [PVar "y", PVar "ys"]]
                    (cons (ICon "(,)" [var "x", var "y"]) (zipList (var "xs") (var "ys")))
                ]
            )
        ,
            ( "minSize"
            ,
                [ equation [PCon "Zero" [], PWild] zero
                , equation [PWild, PCon "Zero" []] zero
                , equation [PCon "Succ" [PVar "m"], PCon "Succ" [PVar "n"]] (suc (minSize (var "m") (var "n")))
                ]
            )
        ,
            ( "++"
            ,
                [ equation [PCon "[]" [], PVar "ys"] (var "ys")
                , equation [PCon ":" [PVar "x", PVar "xs"], PVar "ys"] (cons (var "x") (append (var "xs") (var "ys")))
                ]
            )
        ,
            ( "reverseOnto"
            ,
                [ equation [PCon "[]" [], PVar "acc"] (var "acc")
                , equation [PCon ":" [PVar "x", PVar "xs"], PVar "acc"] (reverseOnto (var "xs") (cons (var "x") (var "acc")))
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

-- | The constructors of the data types.
datatypes :: Map.Map Name [Name]
datatypes =
    Map.fromList
        [("Nat", ["Zero", "Succ"]), ("[]", ["[]", ":"]), ("LE", ["ZleN", "SleS"]), ("Vec", ["VNil", "VCons"]), ("Void", [])]

-- | Variables of type Nat.
nats :: [Name] -> [(Name, Type)]
nats names = [(name, nat) | name <- names]

-- | A lemma with dependent parameters of the given types.
lemma :: Name -> [(Name, Type)] -> Type -> Component
lemma name parameters = Component name ["a", "b"] [] [Foreach parameter typ | (parameter, typ) <- parameters]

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

{- | A lemma with a proof parameter and implicit variables: congruence on
the left argument of 'plus'.
-}
plusCongLeft :: Component
plusCongLeft =
    Component
        "plusCongLeft"
        ["m", "k", "n"]
        []
        [Argument (var "m" =~ var "k")]
        (plus (var "m") (var "n") =~ plus (var "k") (var "n"))

{- | Whether a candidate must come first or among the first three, whether a
goal has no candidate, and whether a split must come first.
-}
data Expect = First Text | Among Text | Nothing' | FirstSplit Text

-- | A hole: its name, its problem, and a fit that the search must find.
data Hole = Hole Text Problem Expect

-- | A hole in a clause of a definition, with the clause's dependent arguments.
inClause :: Component -> [Index] -> [(Name, Type)] -> [Component] -> Expect -> Hole
inClause definition arguments scope lemmas =
    Hole (renderClause definition arguments) problem
  where
    parameters = [name | Foreach name _ <- componentParameters definition]
    goal = substituteType (Substitution (Map.fromList (zip parameters arguments)) Map.empty) (componentResult definition)
    problem = Problem equations schemes datatypes (Map.fromList scope) lemmas [] (Just (Induction definition arguments [])) goal

-- | A hole outside an induction, with hypotheses in scope.
outside :: Text -> [(Name, Type)] -> [Component] -> [(Name, Type)] -> Type -> Expect -> Hole
outside name scope lemmas hypotheses goal = Hole name (Problem equations schemes datatypes (Map.fromList scope) lemmas hypotheses Nothing goal)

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
        (First "lengthZip xs ys")
    , outside "plusZeroAt k = _" (nats ["k"]) [plusZero, plusSucc] [] (plus (var "k") zero =~ var "k") (First "plusZero k")
    , inClause plusZero [zero] [] [] (First "Refl")
    , inClause plusZero [suc (var "m")] (nats ["m"]) [] (First "case plusZero m of Refl -> Refl")
    , inClause plusComm [var "m", zero] (nats ["m"]) [plusZero, plusSucc] (First "plusZero m")
    , inClause
        plusComm
        [var "m", suc (var "k")]
        (nats ["m", "k"])
        [plusZero, plusSucc]
        (First "case plusSucc m k of Refl -> case plusComm m k of Refl -> Refl")
    , inClause
        lengthAppend
        [cons (var "x") (var "xs"), var "ys"]
        [("x", TVar "a"), ("xs", list), ("ys", list)]
        [plusZero, plusSucc]
        (First "case lengthAppend xs ys of Refl -> Refl")
    , inClause
        plusAssoc
        [suc (var "m"), var "n", var "p"]
        (nats ["m", "n", "p"])
        [plusZero, plusSucc, plusComm]
        (First "case plusAssoc m n p of Refl -> Refl")
    , inClause
        lengthReverseOnto
        [cons (var "x") (var "xs"), var "acc"]
        [("x", TVar "a"), ("xs", list), ("acc", list)]
        [plusZero, plusSucc]
        (First "case lengthReverseOnto xs (x : acc) of Refl -> case plusSucc (size xs) (size acc) of Refl -> Refl")
    , outside
        "plusRearrange m n p q = _"
        (nats ["m", "n", "p", "q"])
        [plusAssoc]
        []
        (plus (plus (var "m") (var "n")) (plus (var "p") (var "q")) =~ plus (plus (var "m") (plus (var "n") (var "p"))) (var "q"))
        (First "case plusAssoc (plus m n) p q of Refl -> case plusAssoc m n p of Refl -> Refl")
    , outside
        "succOf h = _"
        (nats ["a", "b", "c"])
        []
        [("h", plus (var "a") (var "b") =~ var "c")]
        (suc (plus (var "a") (var "b")) =~ suc (var "c"))
        (First "case h of Refl -> Refl")
    , outside
        "dropZero m n = _"
        (nats ["m", "n"])
        [plusZero, plusCongLeft]
        []
        (plus (plus (var "m") zero) (var "n") =~ plus (var "m") (var "n"))
        (Among "plusCongLeft (plusZero m)")
    , inClause
        plusZero
        [var "m"]
        (nats ["m"])
        []
        (FirstSplit "case m of { Zero -> Refl; Succ m' -> (case plusZero m' of Refl -> Refl) }")
    , inClause
        plusComm
        [var "m", var "n"]
        (nats ["m", "n"])
        [plusZero, plusSucc]
        ( FirstSplit
            "case m of { Zero -> (case plusZero n of Refl -> Refl); Succ m' -> (case plusComm m' n of Refl -> case plusSucc n m' of Refl -> Refl) }"
        )
    , inClause
        lengthAppend
        [var "xs", var "ys"]
        [("xs", list), ("ys", list)]
        [plusZero, plusSucc]
        (FirstSplit "case xs of { [] -> Refl; x : xs' -> (case lengthAppend xs' ys of Refl -> Refl) }")
    , inClause
        plusAssoc
        [var "m", var "n", var "p"]
        (nats ["m", "n", "p"])
        [plusZero, plusSucc]
        (FirstSplit "case m of { Zero -> Refl; Succ m' -> (case plusAssoc m' n p of Refl -> Refl) }")
    , inClause
        lengthReverseOnto
        [var "xs", var "acc"]
        [("xs", list), ("acc", list)]
        [plusZero, plusSucc]
        ( FirstSplit
            "case xs of { [] -> Refl; x : xs' -> (case lengthReverseOnto xs' (x : acc) of Refl -> case plusSucc (size xs') (size acc) of Refl -> Refl) }"
        )
    ]

-- PLFH: the lemmas of the Induction chapter, with times, pow, and monus.

times, pow, monus :: Index -> Index -> Index
times m n = call "times" [m, n]
pow m n = call "pow" [m, n]
monus m n = call "monus" [m, n]

-- | The equations of the Naturals chapter of PLFH.
plfhEquations :: Equations
plfhEquations =
    equations
        <> Map.fromList
            [
                ( "times"
                ,
                    [ equation [PCon "Zero" [], PWild] zero
                    , equation [PCon "Succ" [PVar "m"], PVar "n"] (plus (var "n") (times (var "m") (var "n")))
                    ]
                )
            ,
                ( "pow"
                ,
                    [ equation [PWild, PCon "Zero" []] (suc zero)
                    , equation [PVar "m", PCon "Succ" [PVar "n"]] (times (var "m") (pow (var "m") (var "n")))
                    ]
                )
            ,
                ( "monus"
                ,
                    [ equation [PVar "m", PCon "Zero" []] (var "m")
                    , equation [PCon "Zero" [], PCon "Succ" [PWild]] zero
                    , equation [PCon "Succ" [PVar "m"], PCon "Succ" [PVar "n"]] (monus (var "m") (var "n"))
                    ]
                )
            ]

plfhSchemes :: Map.Map Name Scheme
plfhSchemes = schemes <> Map.fromList [(name, Scheme [] [nat, nat] nat) | name <- ["times", "pow", "monus"]]

-- | A lemma over naturals.
natLemma :: Name -> [Name] -> Type -> Component
natLemma name parameters = lemma name [(parameter, nat) | parameter <- parameters]

-- | The lemmas of the Induction chapter, in the order of the chapter.
plfhLemmas :: [Component]
plfhLemmas =
    [ plusAssoc
    , natLemma "plusIdentityR" ["m"] (plus (var "m") zero =~ var "m")
    , natLemma "plusSuc" ["m", "n"] (plus (var "m") (suc (var "n")) =~ suc (plus (var "m") (var "n")))
    , plusComm
    , natLemma
        "plusSwap"
        ["m", "n", "p"]
        (plus (var "m") (plus (var "n") (var "p")) =~ plus (var "n") (plus (var "m") (var "p")))
    , natLemma
        "timesDistribPlus"
        ["m", "n", "p"]
        (times (plus (var "m") (var "n")) (var "p") =~ plus (times (var "m") (var "p")) (times (var "n") (var "p")))
    , natLemma
        "timesAssoc"
        ["m", "n", "p"]
        (times (times (var "m") (var "n")) (var "p") =~ times (var "m") (times (var "n") (var "p")))
    , natLemma "timesZeroR" ["m"] (times (var "m") zero =~ zero)
    , natLemma "timesSuccR" ["m", "n"] (times (var "m") (suc (var "n")) =~ plus (var "m") (times (var "m") (var "n")))
    , natLemma "timesComm" ["m", "n"] (times (var "m") (var "n") =~ times (var "n") (var "m"))
    , natLemma "zeroMonus" ["n"] (monus zero (var "n") =~ zero)
    , natLemma
        "monusPlusAssoc"
        ["m", "n", "p"]
        (monus (monus (var "m") (var "n")) (var "p") =~ monus (var "m") (plus (var "n") (var "p")))
    , natLemma
        "timesSwap"
        ["m", "n", "p"]
        (times (var "m") (times (var "n") (var "p")) =~ times (var "n") (times (var "m") (var "p")))
    , natLemma
        "timesInterchange"
        ["a", "b", "c", "d"]
        ( times (times (var "a") (var "b")) (times (var "c") (var "d"))
            =~ times (times (var "a") (var "c")) (times (var "b") (var "d"))
        )
    , natLemma
        "powPlus"
        ["m", "n", "p"]
        (pow (var "m") (plus (var "n") (var "p")) =~ times (pow (var "m") (var "n")) (pow (var "m") (var "p")))
    , natLemma
        "powTimes"
        ["m", "n", "p"]
        (pow (pow (var "m") (var "n")) (var "p") =~ pow (var "m") (times (var "n") (var "p")))
    ]

-- | A lemma of the chapter by name.
plfhLemma :: Name -> Component
plfhLemma name = case [c | c <- plfhLemmas, componentName c == name] of
    c : _ -> c
    [] -> error ("no PLFH lemma " <> Text.unpack name)

-- | The lemmas of the chapter before a lemma: the ones that its proof can use.
before :: Name -> [Component]
before name = takeWhile ((/= name) . componentName) plfhLemmas

-- | A hole in a clause of a PLFH lemma, with the lemmas before it.
plfhClause :: Name -> [Index] -> [Name] -> Expect -> Hole
plfhClause name arguments scope expect =
    Hole (renderClause definition arguments) problem expect
  where
    definition = plfhLemma name
    parameters = [parameter | Foreach parameter _ <- componentParameters definition]
    goal = substituteType (Substitution (Map.fromList (zip parameters arguments)) Map.empty) (componentResult definition)
    problem =
        Problem
            plfhEquations
            plfhSchemes
            datatypes
            (Map.fromList (nats scope))
            (before name)
            []
            (Just (Induction definition arguments []))
            goal

plfhHoles :: [Hole]
plfhHoles =
    [ plfhClause
        "plusSwap"
        [var "m", var "n", var "p"]
        ["m", "n", "p"]
        (First "case plusAssoc m n p of Refl -> case plusComm m n of Refl -> case plusAssoc n m p of Refl -> Refl")
    , plfhClause
        "timesDistribPlus"
        [suc (var "m"), var "n", var "p"]
        ["m", "n", "p"]
        (First "case timesDistribPlus m n p of Refl -> case plusAssoc p (times m p) (times n p) of Refl -> Refl")
    , plfhClause
        "timesAssoc"
        [suc (var "m"), var "n", var "p"]
        ["m", "n", "p"]
        (First "case timesDistribPlus n (times m n) p of Refl -> case timesAssoc m n p of Refl -> Refl")
    , plfhClause "timesZeroR" [suc (var "m")] ["m"] (First "timesZeroR m")
    , plfhClause
        "timesSuccR"
        [suc (var "m"), var "n"]
        ["m", "n"]
        (First "case timesSuccR m n of Refl -> case plusSwap n m (times m n) of Refl -> Refl")
    , plfhClause "timesComm" [zero, var "n"] ["n"] (First "case timesZeroR n of Refl -> Refl")
    , plfhClause
        "timesComm"
        [suc (var "m"), var "n"]
        ["m", "n"]
        (First "case timesComm m n of Refl -> case timesSuccR n m of Refl -> Refl")
    , plfhClause
        "timesSwap"
        [var "m", var "n", var "p"]
        ["m", "n", "p"]
        (First "case timesAssoc m n p of Refl -> case timesComm m n of Refl -> case timesAssoc n m p of Refl -> Refl")
    , plfhClause
        "timesInterchange"
        [var "a", var "b", var "c", var "d"]
        ["a", "b", "c", "d"]
        ( First
            "case timesAssoc a b (times c d) of Refl -> case timesSwap b c d of Refl -> case timesAssoc a c (times b d) of Refl -> Refl"
        )
    , plfhClause
        "powPlus"
        [var "m", suc (var "k"), var "p"]
        ["m", "k", "p"]
        (First "case powPlus m k p of Refl -> case timesAssoc m (pow m k) (pow m p) of Refl -> Refl")
    , plfhClause
        "powTimes"
        [var "m", var "n", suc (var "k")]
        ["m", "n", "k"]
        (First "case powTimes m n k of Refl -> case powPlus m n (times n k) of Refl -> case timesSuccR n k of Refl -> Refl")
    , plfhClause "timesZeroR" [var "m"] ["m"] (FirstSplit "case m of { Zero -> Refl; Succ m' -> timesZeroR m' }")
    , plfhClause
        "timesDistribPlus"
        [var "m", var "n", var "p"]
        ["m", "n", "p"]
        ( FirstSplit
            "case m of { Zero -> Refl; Succ m' -> (case timesDistribPlus m' n p of Refl -> case plusAssoc p (times m' p) (times n p) of Refl -> Refl) }"
        )
    , plfhClause
        "timesAssoc"
        [var "m", var "n", var "p"]
        ["m", "n", "p"]
        ( FirstSplit
            "case m of { Zero -> Refl; Succ m' -> (case timesDistribPlus n (times m' n) p of Refl -> case timesAssoc m' n p of Refl -> Refl) }"
        )
    , plfhClause
        "timesSuccR"
        [var "m", var "n"]
        ["m", "n"]
        ( FirstSplit
            "case m of { Zero -> Refl; Succ m' -> (case timesSuccR m' n of Refl -> case plusSwap n m' (times m' n) of Refl -> Refl) }"
        )
    ]

-- Goals of relations and vectors.

-- | The order of the naturals, @LE m n@.
le :: Index -> Index -> Type
le m n = TCon "LE" [TIndex m, TIndex n]

-- | Vectors of a type, with a length.
vec :: Type -> Index -> Type
vec a n = TCon "Vec" [a, TIndex n]

elementType :: Type
elementType = TVar "a"

-- | The constructors of LE and Vec, and functions on them.
indexedComponents :: [Component]
indexedComponents =
    [ Component "ZleN" ["n"] [] [] (le zero (var "n"))
    , Component "SleS" ["m", "n"] [] [Argument (le (var "m") (var "n"))] (le (suc (var "m")) (suc (var "n")))
    , Component "VNil" ["a"] [] [] (vec elementType zero)
    , Component
        "VCons"
        ["a", "n"]
        []
        [Argument elementType, Argument (vec elementType (var "n"))]
        (vec elementType (suc (var "n")))
    , Component
        "vappend"
        ["a", "m", "n"]
        []
        [Argument (vec elementType (var "m")), Argument (vec elementType (var "n"))]
        (vec elementType (plus (var "m") (var "n")))
    ]

leRefl, plusMonoR, replicateV :: Component
leRefl = Component "leRefl" [] [] [Foreach "n" nat] (le (var "n") (var "n"))
plusMonoR =
    Component
        "plusMonoR"
        ["p", "q"]
        []
        [Foreach "n" nat, Argument (le (var "p") (var "q"))]
        (le (plus (var "n") (var "p")) (plus (var "n") (var "q")))
replicateV = Component "replicateV" ["a"] [] [Foreach "n" nat, Argument elementType] (vec elementType (var "n"))

-- | A hole of a relation or a vector, with its scope and an induction hypothesis.
indexedHole :: Text -> [(Name, Type)] -> Maybe (Component, [Index]) -> Type -> Expect -> Hole
indexedHole name scope induction goal =
    Hole
        name
        ( Problem
            equations
            schemes
            datatypes
            (Map.fromList scope)
            indexedComponents
            []
            ((\(definition, arguments) -> Induction definition arguments []) <$> induction)
            goal
        )

-- | A hole in a clause of a definition: the goal is its result under the clause's arguments.
indexedClause :: Component -> [Index] -> [(Name, Type)] -> Expect -> Hole
indexedClause definition arguments scope =
    indexedHole (renderClause definition arguments) scope (Just (definition, arguments)) goal
  where
    bindings = [(name, argument) | (Foreach name _, argument) <- zip (componentParameters definition) arguments]
    goal = substituteType (Substitution (Map.fromList bindings) Map.empty) (componentResult definition)

leTrans :: Component
leTrans =
    Component
        "leTrans"
        ["m", "n", "p"]
        []
        [Argument (le (var "m") (var "n")), Argument (le (var "n") (var "p"))]
        (le (var "m") (var "p"))

vappend :: Component
vappend =
    Component
        "vappend"
        ["a", "m", "n"]
        []
        [Argument (vec elementType (var "m")), Argument (vec elementType (var "n"))]
        (vec elementType (plus (var "m") (var "n")))

indexedHoles :: [Hole]
indexedHoles =
    [ indexedHole "oneLeTwo = _" [] Nothing (le (suc zero) (suc (suc zero))) (First "SleS ZleN")
    , indexedClause leRefl [zero] [] (First "ZleN")
    , indexedClause leRefl [suc (var "n")] (nats ["n"]) (First "SleS (leRefl n)")
    , indexedClause plusMonoR [zero, var "pq"] [("pq", le (var "p") (var "q"))] (First "pq")
    , indexedClause
        plusMonoR
        [suc (var "n"), var "pq"]
        (nats ["n"] <> [("pq", le (var "p") (var "q"))])
        (First "SleS (plusMonoR n pq)")
    , indexedHole
        "twoOf x = _"
        [("x", elementType)]
        Nothing
        (vec elementType (suc (suc zero)))
        (First "VCons x (VCons x VNil)")
    , indexedHole
        "appendBoth xs ys = _"
        [("xs", vec elementType (var "m")), ("ys", vec elementType (var "n"))]
        Nothing
        (vec elementType (plus (var "m") (var "n")))
        (First "vappend xs ys")
    , indexedHole
        "consFront x ys = _"
        [("x", elementType), ("ys", vec elementType (var "n"))]
        Nothing
        (vec elementType (suc (var "n")))
        (First "VCons x ys")
    , indexedClause
        replicateV
        [suc (var "n"), var "x"]
        (nats ["n"] <> [("x", elementType)])
        (First "VCons x (replicateV n x)")
    , indexedClause leRefl [var "n"] (nats ["n"]) (FirstSplit "case n of { Zero -> ZleN; Succ n' -> SleS (leRefl n') }")
    , indexedClause
        plusMonoR
        [var "n", var "pq"]
        (nats ["n"] <> [("pq", le (var "p") (var "q"))])
        (FirstSplit "case n of { Zero -> pq; Succ n' -> SleS (plusMonoR n' pq) }")
    , indexedClause
        leTrans
        [var "pmn", var "pnp"]
        [("pmn", le (var "m") (var "n")), ("pnp", le (var "n") (var "p"))]
        (FirstSplit "case pmn of { ZleN -> ZleN; SleS pmn' -> (case pnp of { SleS pnp' -> SleS (leTrans pmn' pnp') }) }")
    , indexedClause
        vappend
        [var "xs", var "ys"]
        [("xs", vec elementType (var "m")), ("ys", vec elementType (var "n"))]
        (FirstSplit "case xs of { VNil -> ys; VCons x xs' -> VCons x (vappend xs' ys) }")
    , indexedClause
        replicateV
        [var "n", var "x"]
        (nats ["n"] <> [("x", elementType)])
        (FirstSplit "case n of { Zero -> VNil; Succ n' -> VCons x (replicateV n' x) }")
    , transportHole
        "vecPlusZero n v = _"
        [("v", vec elementType (var "n"))]
        (vec elementType (plus (var "n") zero))
        "case plusZero n of Refl -> v"
    , transportHole "leSelfPlusZero n = _" [] (le (var "n") (plus (var "n") zero)) "case plusZero n of Refl -> leRefl n"
    ]

-- | Evidence that a position of an environment holds a closure, as in PLFH's BigStep chapter.
envLookup :: Index -> Index -> Index -> Type
envLookup e x c = TCon "EnvLookup" [TIndex e, TIndex x, TIndex c]

lookupEnv :: Index -> Index -> Index
lookupEnv e x = call "lookupEnv" [e, x]

envEquations :: Equations
envEquations =
    equations
        <> Map.fromList
            [
                ( "lookupEnv"
                ,
                    [ equation [PCon "ECons" [PVar "c", PWild], PCon "FZ" []] (var "c")
                    , equation [PCon "ECons" [PWild, PVar "e"], PCon "FS" [PVar "x"]] (lookupEnv (var "e") (var "x"))
                    ]
                )
            ]

envComponents :: [Component]
envComponents =
    [ Component "ELZ" ["c", "e"] [] [] (envLookup (ICon "ECons" [var "c", var "e"]) (ICon "FZ" []) (var "c"))
    , Component
        "ELS"
        ["e", "x", "c", "other"]
        []
        [Argument (envLookup (var "e") (var "x") (var "c"))]
        (envLookup (ICon "ECons" [var "other", var "e"]) (ICon "FS" [var "x"]) (var "c"))
    ]

lookupEvidence :: Component
lookupEvidence =
    Component
        "lookupEvidence"
        ["e", "x", "c"]
        []
        [Argument (envLookup (var "e") (var "x") (var "c"))]
        (lookupEnv (var "e") (var "x") =~ var "c")

-- | A proof by induction on evidence, with a split on the evidence.
evidenceHole :: Hole
evidenceHole =
    Hole
        "lookupEvidence pr = _"
        ( Problem
            envEquations
            schemes
            (datatypes <> Map.fromList [("EnvLookup", ["ELZ", "ELS"])])
            (Map.fromList [("pr", envLookup (var "e") (var "x") (var "c"))])
            envComponents
            []
            (Just (Induction lookupEvidence [var "pr"] []))
            (lookupEnv (var "e") (var "x") =~ var "c")
        )
        (FirstSplit "case pr of { ELZ -> Refl; ELS pr' -> lookupEvidence pr' }")

-- | A hole whose goal needs an equation of its indices, with leRefl and plusZero.
transportHole :: Text -> [(Name, Type)] -> Type -> Text -> Hole
transportHole name scope goal expected =
    Hole
        name
        ( Problem
            equations
            schemes
            datatypes
            (Map.fromList (nats ["n"] <> scope))
            (leRefl : plusZero : indexedComponents)
            []
            Nothing
            goal
        )
        (First expected)

-- PLFH: the lemmas of the Lists chapter, with map, rev, shunt, and foldr.

mapList, foldPlus :: Index -> Index -> Index
mapList f xs = call "map" [f, xs]
foldPlus z xs = call "foldr" [call "plus" [], z, xs]

rev :: Index -> Index
rev xs = call "rev" [xs]

shunt :: Index -> Index -> Index
shunt xs ys = call "shunt" [xs, ys]

singleton :: Index -> Index
singleton x = cons x nil

-- | The equations of the Lists chapter of PLFH.
listEquations :: Equations
listEquations =
    plfhEquations
        <> Map.fromList
            [
                ( "map"
                ,
                    [ equation [PWild, PCon "[]" []] nil
                    , equation [PVar "f", PCon ":" [PVar "x", PVar "xs"]] (cons (call "f" [var "x"]) (mapList (var "f") (var "xs")))
                    ]
                )
            ,
                ( "rev"
                , [equation [PCon "[]" []] nil, equation [PCon ":" [PVar "x", PVar "xs"]] (append (rev (var "xs")) (singleton (var "x")))]
                )
            ,
                ( "shunt"
                ,
                    [ equation [PCon "[]" [], PVar "ys"] (var "ys")
                    , equation [PCon ":" [PVar "x", PVar "xs"], PVar "ys"] (shunt (var "xs") (cons (var "x") (var "ys")))
                    ]
                )
            ,
                ( "foldr"
                ,
                    [ equation [PWild, PVar "z", PCon "[]" []] (var "z")
                    , equation
                        [PVar "f", PVar "z", PCon ":" [PVar "x", PVar "xs"]]
                        (call "f" [var "x", call "foldr" [var "f", var "z", var "xs"]])
                    ]
                )
            ]

listSchemes :: Map.Map Name Scheme
listSchemes =
    plfhSchemes
        <> Map.fromList
            [ ("map", Scheme ["a", "b"] [functionOf (TVar "a") (TVar "b"), list] (TCon "[]" [TVar "b"]))
            , ("rev", Scheme ["a"] [list] list)
            , ("shunt", Scheme ["a"] [list, list] list)
            , ("foldr", Scheme ["a", "b"] [functionOf (TVar "a") (functionOf (TVar "b") (TVar "b")), TVar "b", list] (TVar "b"))
            ]

functionOf :: Type -> Type -> Type
functionOf argument result = TCon "->" [argument, result]

natList :: Type
natList = TCon "[]" [nat]

-- | The lemmas of the Lists chapter, in the order of the chapter.
listLemmas :: [Component]
listLemmas =
    [ plusAssoc
    , lemma
        "appendAssoc"
        [("xs", list), ("ys", list), ("zs", list)]
        (append (append (var "xs") (var "ys")) (var "zs") =~ append (var "xs") (append (var "ys") (var "zs")))
    , lemma "appendNilR" [("xs", list)] (append (var "xs") nil =~ var "xs")
    , Component
        "mapAppend"
        ["a", "b"]
        []
        [Foreach "f" (functionOf (TVar "a") (TVar "b")), Foreach "xs" list, Foreach "ys" list]
        (mapList (var "f") (append (var "xs") (var "ys")) =~ append (mapList (var "f") (var "xs")) (mapList (var "f") (var "ys")))
    , lemma
        "revAppend"
        [("xs", list), ("ys", list)]
        (rev (append (var "xs") (var "ys")) =~ append (rev (var "ys")) (rev (var "xs")))
    , lemma "revInvolutive" [("xs", list)] (rev (rev (var "xs")) =~ var "xs")
    , lemma "shuntRev" [("xs", list), ("ys", list)] (shunt (var "xs") (var "ys") =~ append (rev (var "xs")) (var "ys"))
    , lemma
        "foldrPlusSeed"
        [("xs", natList), ("z", nat)]
        (foldPlus (var "z") (var "xs") =~ plus (foldPlus zero (var "xs")) (var "z"))
    , lemma
        "foldrPlusAppend"
        [("xs", natList), ("ys", natList)]
        (foldPlus zero (append (var "xs") (var "ys")) =~ plus (foldPlus zero (var "xs")) (foldPlus zero (var "ys")))
    ]

-- | A hole in a clause of a lemma of the Lists chapter, with the lemmas before it.
listClause :: Name -> [Index] -> [(Name, Type)] -> Expect -> Hole
listClause name arguments scope =
    Hole (renderClause definition arguments) problem
  where
    definition = case [c | c <- listLemmas, componentName c == name] of
        c : _ -> c
        [] -> error ("no Lists lemma " <> Text.unpack name)
    bindings = [(parameter, argument) | (Foreach parameter _, argument) <- zip (componentParameters definition) arguments]
    goal = substituteType (Substitution (Map.fromList bindings) Map.empty) (componentResult definition)
    earlier = takeWhile ((/= name) . componentName) listLemmas
    problem =
        Problem
            listEquations
            listSchemes
            datatypes
            (Map.fromList scope)
            earlier
            []
            (Just (Induction definition arguments []))
            goal

listScope :: [Name] -> [(Name, Type)]
listScope names = [(name, if name `elem` ["x", "y"] then TVar "a" else list) | name <- names]

listHoles :: [Hole]
listHoles =
    [ listClause
        "appendAssoc"
        [cons (var "x") (var "xs"), var "ys", var "zs"]
        (listScope ["x", "xs", "ys", "zs"])
        (First "case appendAssoc xs ys zs of Refl -> Refl")
    , listClause "appendNilR" [cons (var "x") (var "xs")] (listScope ["x", "xs"]) (First "case appendNilR xs of Refl -> Refl")
    , listClause
        "mapAppend"
        [var "f", cons (var "x") (var "xs"), var "ys"]
        (("f", functionOf (TVar "a") (TVar "b")) : listScope ["x", "xs", "ys"])
        (First "case mapAppend f xs ys of Refl -> Refl")
    , listClause "revAppend" [nil, var "ys"] (listScope ["ys"]) (Among "sym (appendNilR (rev ys))")
    , listClause
        "revAppend"
        [cons (var "x") (var "xs"), var "ys"]
        (listScope ["x", "xs", "ys"])
        (First "case revAppend xs ys of Refl -> case appendAssoc (rev ys) (rev xs) [x] of Refl -> Refl")
    , listClause
        "revInvolutive"
        [cons (var "x") (var "xs")]
        (listScope ["x", "xs"])
        (First "case revAppend (rev xs) [x] of Refl -> case revInvolutive xs of Refl -> Refl")
    , listClause
        "shuntRev"
        [cons (var "x") (var "xs"), var "ys"]
        (listScope ["x", "xs", "ys"])
        (First "case shuntRev xs (x : ys) of Refl -> case appendAssoc (rev xs) [x] ys of Refl -> Refl")
    , listClause
        "foldrPlusSeed"
        [cons (var "x") (var "xs"), var "z"]
        [("x", nat), ("xs", natList), ("z", nat)]
        (Among "trans (cong (plus x) (foldrPlusSeed xs z)) (sym (plusAssoc x (foldr plus Zero xs) z))")
    , listClause
        "foldrPlusAppend"
        [cons (var "x") (var "xs"), var "ys"]
        [("x", nat), ("xs", natList), ("ys", natList)]
        (Among "trans (cong (plus x) (foldrPlusAppend xs ys)) (sym (plusAssoc x (foldr plus Zero xs) (foldr plus Zero ys)))")
    , listClause
        "revAppend"
        [var "xs", var "ys"]
        (listScope ["xs", "ys"])
        ( FirstSplit
            "case xs of { [] -> (case appendNilR (rev ys) of Refl -> Refl); x : xs' -> (case revAppend xs' ys of Refl -> case appendAssoc (rev ys) (rev xs') [x] of Refl -> Refl) }"
        )
    ]

{- | Holes with every lemma of the Induction and the Lists chapters in scope,
as a module that imports both chapters has them: the scale that a typed hole
meets.
-}
wideHoles :: [Hole]
wideHoles =
    [ wide
        "timesInterchange"
        [var "a", var "b", var "c", var "d"]
        (nats ["a", "b", "c", "d"])
        ( First
            "case timesAssoc a b (times c d) of Refl -> case timesSwap b c d of Refl -> case timesAssoc a c (times b d) of Refl -> Refl"
        )
    , wide
        "timesSuccR"
        [suc (var "m"), var "n"]
        (nats ["m", "n"])
        (First "case timesSuccR m n of Refl -> case plusSwap n m (times m n) of Refl -> Refl")
    , wide
        "powTimes"
        [var "m", var "n", suc (var "k")]
        (nats ["m", "n", "k"])
        (First "case powTimes m n k of Refl -> case powPlus m n (times n k) of Refl -> case timesSuccR n k of Refl -> Refl")
    , wide
        "revInvolutive"
        [cons (var "x") (var "xs")]
        (listScope ["x", "xs"])
        (First "case revAppend (rev xs) [x] of Refl -> case revInvolutive xs of Refl -> Refl")
    , wide
        "foldrPlusAppend"
        [cons (var "x") (var "xs"), var "ys"]
        [("x", nat), ("xs", natList), ("ys", natList)]
        (Among "trans (cong (plus x) (foldrPlusAppend xs ys)) (sym (plusAssoc x (foldr plus Zero xs) (foldr plus Zero ys)))")
    ]
  where
    library = plfhLemmas <> listLemmas
    wide name arguments scope =
        Hole ("wide: " <> renderClause definition arguments) problem
      where
        definition = case [c | c <- library, componentName c == name] of
            c : _ -> c
            [] -> error ("no lemma " <> Text.unpack name)
        bindings = [(parameter, argument) | (Foreach parameter _, argument) <- zip (componentParameters definition) arguments]
        goal = substituteType (Substitution (Map.fromList bindings) Map.empty) (componentResult definition)
        problem =
            Problem
                listEquations
                listSchemes
                datatypes
                (Map.fromList scope)
                library
                []
                (Just (Induction definition arguments []))
                goal

-- | A goal without a proof from the lemmas: the search must end without a candidate.
unprovable :: Hole
unprovable = outside "plusLeft m n = _" (nats ["m", "n"]) [plusZero, plusSucc] [] (plus (var "m") (var "n") =~ var "m") Nothing'

{- | A goal whose index variables are not terms of the scope: a dependent
argument must be a term, so plusComm p q is not a candidate.
-}
notTerms :: Hole
notTerms = outside "commOfTypes = _" [] [plusComm] [] (plus (var "p") (var "q") =~ plus (var "q") (var "p")) Nothing'

{- | Whether a derivation proves the equation of the two sides, by a check
that does not use the automaton. A use matches the two sides with its two
sides and checks its proofs against its parameters. A Trans gets its middle
term from 'rightOf'. A Cong checks the arguments at its positions.
-}
proves :: Problem -> Derivation -> (Index, Index) -> Bool
proves problem derivation (left, right) = case derivation of
    Node Refl [] -> left == right
    -- The search decides that the type has no value; the check does not
    -- type the variable or the call.
    Node (Eliminate name) [] -> name `Map.member` problemScope problem || name `elem` map fst (problemHypotheses problem)
    Node Contradiction [_] -> True
    Node Trans [first, second] -> case rightOf problem first left of
        Just middle -> proves problem first (left, middle) && proves problem second (middle, right)
        Nothing -> False
    Node (Cong source positions) children -> case (left, right) of
        (ICon c ls, ICon c' rs) -> source == left && c == c' && congruent ls rs positions children
        (ICall f ls, ICall f' rs) -> source == left && f == f' && congruent ls rs positions children
        _ -> False
    Node (Use _ name arguments direction) children -> case lookupRule problem name of
        Just (parameters', implicits, (l, r)) ->
            let (sideLeft, sideRight) = if direction == Forward then (l, r) else (r, l)
                parameters = [name' | Foreach name' _ <- parameters']
                binders = Set.fromList (parameters <> implicits)
                -- One argument for each parameter: a dependent one is given, and an
                -- ordinary one is a child or a fixed variable of the scope.
                pairs = zip parameters' (arguments <> repeat Child)
                fixed = [(typ, scoped) | (Argument typ, Given (IVar v)) <- pairs, Just scoped <- [Map.lookup v (problemScope problem)]]
                proofs = [typ | (Argument typ, Child) <- pairs]
                explicit = do
                    let given = Substitution (Map.fromList [(name', index) | (Foreach name' _, Given index) <- pairs]) Map.empty
                    foldM
                        (\substitution (typ, scoped) -> matchType binders substitution typ (normalType (problemEquations problem) scoped))
                        given
                        fixed
                bound = do
                    start <- explicit
                    first <- matchIndex binders start sideLeft left <|> complete binders start sideLeft
                    matchIndex binders first sideRight right <|> complete binders first sideRight
             in case bound of
                    Just substitution ->
                        normal problem substitution sideLeft == left
                            && normal problem substitution sideRight == right
                            && length fixed == length [() | (Argument _, Given _) <- pairs]
                            && length proofs == length children
                            && and
                                [ maybe
                                    False
                                    (proves problem child)
                                    (sidesOf (TCon ":~:" [TIndex (normal problem substitution pl), TIndex (normal problem substitution pr)]))
                                | (proof, child) <- zip proofs children
                                , Just (pl, pr) <- [sidesOf proof]
                                ]
                    Nothing -> False
        Nothing -> False
    _ -> False
  where
    congruent ls rs positions children =
        length ls == length rs
            && length positions == length children
            && and [l == r | (i, l, r) <- zip3 [0 :: Int ..] ls rs, i `notElem` positions]
            && and [proves problem child (ls !! i, rs !! i) | (i, child) <- zip positions children]
    complete binders substitution side
        | all (`Map.member` substitutionIndices substitution) (Set.filter (`Set.member` binders) (variables side)) =
            Just substitution
        | otherwise = Nothing

-- | A side of a rule under bindings, in normal form.
normal :: Problem -> Substitution -> Index -> Index
normal problem substitution side = normalForm (problemEquations problem) (substituteIndex (substitutionIndices substitution) side)

-- | The variables of an index term, also the functions that it calls.
variables :: Index -> Set.Set Name
variables index = case index of
    IVar v -> Set.singleton v
    ICon _ xs -> Set.unions (map variables xs)
    ICall f xs -> Set.insert f (Set.unions (map variables xs))

-- | The sides of an equality type.
sidesOf :: Type -> Maybe (Index, Index)
sidesOf typ = case typ of
    TCon ":~:" [TIndex l, TIndex r] -> Just (l, r)
    _ -> Nothing

{- | The explicit parameters, the implicit variables, the conclusion, and the
proof parameters of a lemma, the induction hypothesis, or a hypothesis.
-}
lookupRule :: Problem -> Name -> Maybe ([Parameter], [Name], (Index, Index))
lookupRule problem name =
    case [ c
         | c <-
            problemComponents problem
                <> maybe
                    []
                    (\induction -> inductionComponent induction : map mutualComponent (inductionMutual induction))
                    (problemInduction problem)
         , componentName c == name
         ] of
        c : _ -> do
            sides <- sidesOf (componentResult c)
            pure (componentParameters c, componentTypeVariables c, sides)
        [] -> do
            typ <- lookup name (problemHypotheses problem)
            sides <- sidesOf typ
            pure ([], [], sides)

{- | What a derivation rewrites an index term into, by a check that does not
use the automaton: a use matches the term with its side and gives its other
side, a Cong rewrites the arguments of the term at its positions, a Trans
composes its two children, and Refl leaves the term. A use binds the
variables that its side does not bind from the proofs of its parameters.
-}
rightOf :: Problem -> Derivation -> Index -> Maybe Index
rightOf problem derivation left = case derivation of
    Node Refl [] -> Just left
    Node Trans [first, second] -> rightOf problem first left >>= rightOf problem second
    Node (Cong source positions) children
        | source == left && length positions == length children -> case left of
            ICon c ls -> ICon c <$> rewriteAt ls positions children
            ICall f ls -> ICall f <$> rewriteAt ls positions children
            _ -> Nothing
    Node (Use _ name arguments direction) children -> do
        (parameters', implicits, (l, r)) <- lookupRule problem name
        let (side, other) = if direction == Forward then (l, r) else (r, l)
            parameters = [name' | Foreach name' _ <- parameters']
            pairs = zip parameters' (arguments <> repeat Child)
            proofs = [typ | (Argument typ, Child) <- pairs]
            binders = Set.fromList (parameters <> implicits)
        -- A fixed variable of the scope binds the variables of its parameter's type.
        explicit <-
            foldM
                ( \substitution (typ, v) -> do
                    scoped <- Map.lookup v (problemScope problem)
                    matchType binders substitution typ (normalType (problemEquations problem) scoped)
                )
                (Substitution (Map.fromList [(name', index) | (Foreach name' _, Given index) <- pairs]) Map.empty)
                [(typ, v) | (Argument typ, Given (IVar v)) <- pairs]
        let bindProof substitution (proof, child) = do
                (proofLeft, proofRight) <- sidesOf proof
                end <- rightOf problem child (normal problem substitution proofLeft)
                matchIndex binders substitution proofRight end
        -- The raw side matches, so that a binder and a scope variable with
        -- one name stay apart.
        matched <- matchIndex binders explicit side left <|> ifComplete explicit binders side
        bound <- foldM bindProof matched (zip proofs children)
        let unbound = Set.filter (`Map.notMember` substitutionIndices bound) (Set.filter (`Set.member` binders) (variables other))
        if normal problem bound side == left && Set.null unbound then Just (normal problem bound other) else Nothing
    _ -> Nothing
  where
    -- A side whose variables all have bindings needs no match: its normal
    -- form decides.
    ifComplete substitution binders side
        | all (`Map.member` substitutionIndices substitution) (Set.filter (`Set.member` binders) (variables side)) =
            Just substitution
        | otherwise = Nothing
    rewriteAt ls positions children =
        sequence
            [ maybe (Just l) (\child -> rightOf problem child l) (lookup i (zip positions children))
            | (i, l) <- zip [0 :: Int ..] ls
            ]

-- Negations: a function from a type with no value, and a hypothesis of one.
absurdHoles :: [Hole]
absurdHoles =
    [ indexedHole "zeroNeqSucc = _" [] Nothing (zeroSucc `functionOf` void) (First "\\case {}")
    , outside "fromAbsurd eq = _" [] [] [("eq", zeroSucc)] void (First "case eq of {}")
    , indexedHole "succNotLeZero = _" [] Nothing (le (suc (var "m")) zero `functionOf` void) (First "\\case {}")
    , indexedHole "zeroLeAny = _" [] Nothing (le zero (var "m") `functionOf` void) Nothing'
    , indexedHole "succLeZero p = _" [("p", le (suc (var "m")) zero)] Nothing (zero =~ suc zero) (First "case p of {}")
    , Hole
        "succLeSelf p = _"
        ( Problem
            equations
            schemes
            datatypes
            (Map.fromList [("p", le (suc (var "m")) (var "m"))])
            [ltIrrefl]
            []
            Nothing
            (zero =~ suc zero)
        )
        (First "case ltIrrefl p of {}")
    ]
  where
    zeroSucc = zero =~ suc (var "n")
    void = TCon "Void" []
    -- A lemma whose result type has no value.
    ltIrrefl = Component "ltIrrefl" ["n"] [] [Argument (le (suc (var "n")) (var "n"))] void

-- The induction hypothesis on two fields of evidence, whose sides are bare
-- variables: its fixed arguments bind them.
leAntisymHole :: Hole
leAntisymHole =
    indexedHole
        "leAntisym (SleS p) (SleS q) = _"
        [("p", le (var "m1") (var "n1")), ("q", le (var "n1") (var "m1"))]
        (Just (leAntisym, [ICon "SleS" [var "p"], ICon "SleS" [var "q"]]))
        (suc (var "m1") =~ suc (var "n1"))
        (First "case leAntisym p q of Refl -> Refl")
  where
    leAntisym =
        Component
            "leAntisym"
            ["m", "n"]
            []
            [Argument (le (var "m") (var "n")), Argument (le (var "n") (var "m"))]
            (var "m" =~ var "n")

-- A negation from a match on Refl, and the step case of a decision
-- procedure: a match on the recursive call.
decisionHoles :: [Hole]
decisionHoles =
    [ Hole
        "succNeq neq = _"
        ( decisionProblem
            [("neq", (var "m" =~ var "n") `functionOf` void)]
            Nothing
            ((suc (var "m") =~ suc (var "n")) `functionOf` void)
        )
        (First "\\Refl -> neq Refl")
    , Hole
        "decEqNat (Succ m) (Succ n) = _"
        ( decisionProblem
            []
            (Just (Induction decEqNat [suc (var "m"), suc (var "n")] []))
            (dec (suc (var "m") =~ suc (var "n")))
        )
        (FirstSplit "case decEqNat m n of { Yes r1 -> Yes (case r1 of Refl -> Refl); No r1 -> No (\\Refl -> r1 Refl) }")
    ]
  where
    void = TCon "Void" []
    dec p = TCon "Dec" [p]
    decEqNat = Component "decEqNat" [] [] [Foreach "m" nat, Foreach "n" nat] (dec (var "m" =~ var "n"))
    decisionProblem scope =
        Problem
            equations
            schemes
            (Map.insert "Dec" ["Yes", "No"] datatypes)
            (Map.fromList (nats ["m", "n"] <> scope))
            [ Component "Yes" ["p"] [] [Argument (TVar "p")] (dec (TVar "p"))
            , Component "No" ["p"] [] [Argument (TVar "p" `functionOf` void)] (dec (TVar "p"))
            ]
            []

main :: IO ()
main = do
    hSetBuffering stdout LineBuffering
    failures <-
        fmap concat . mapM run $
            holes
                <> [unprovable, notTerms]
                <> plfhHoles
                <> indexedHoles
                <> listHoles
                <> [evidenceHole]
                <> wideHoles
                <> absurdHoles
                <> [leAntisymHole]
                <> decisionHoles
    unless (null failures) $ do
        mapM_ Text.putStrLn failures
        exitFailure
  where
    run (Hole name problem expect) = do
        start <- getMonotonicTime
        let goal = case problemGoal problem of
                TCon ":~:" [TIndex l, TIndex r] -> Just (normalForm (problemEquations problem) l, normalForm (problemEquations problem) r)
                _ -> Nothing
            found = search defaultLimits problem
            -- The check knows the steps of equality proofs only.
            unsound = [renderDerivation d | Just sides <- [goal], d <- take 30 (searchDerivations found), not (proves problem d sides)]
            texts = take 3 (candidates defaultLimits problem)
            splitTexts = case expect of
                FirstSplit _ -> take 2 (splits defaultLimits problem)
                _ -> []
        _ <- evaluate (length unsound + sum (map Text.length texts))
        end <- getMonotonicTime
        Text.putStrLn name
        forM_ (texts <> splitTexts) $ \text -> Text.putStrLn ("    " <> text)
        when (null texts && null splitTexts) $ Text.putStrLn "    no candidate"
        Text.putStrLn
            $ Text.pack
            $ "    -- "
                <> show (searchStates found)
                <> " states"
                <> (if searchTruncated found then ", truncated" else "")
                <> ", "
                <> show (round ((end - start) * 1000) :: Int)
                <> " ms"
        pure $
            [name <> ": unsound derivation " <> text | text <- unsound] <> case expect of
                First expected -> [name <> ": the first candidate is not " <> expected | take 1 texts /= [expected]]
                Among expected -> [name <> ": no candidate " <> expected | expected `notElem` texts]
                Nothing' -> [name <> ": a candidate for a goal without a proof" | not (null texts)]
                FirstSplit expected -> [name <> ": the first split is not " <> expected | take 1 splitTexts /= [expected]]
