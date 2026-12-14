module Main (main) where

import System.Directory (findExecutable)
import System.Exit (die)
import Test.Hspec (hspec)

import qualified Data.CFTA.AbstractionSpec
import qualified Data.CFTA.EGraph.ProofSpec
import qualified Data.CFTA.EGraphSpec
import qualified Data.CFTA.Equality.ConstraintSpec
import qualified Data.CFTA.Equality.FTASpec
import qualified Data.CFTA.EqualitySpec
import qualified Data.CFTA.Internal.UnionFindSpec
import qualified Data.CFTA.Language.MergeSpec
import qualified Data.CFTA.Language.SourceSpec
import qualified Data.CFTA.LanguageSpec
import qualified Data.CFTA.LoweringSpec
import qualified Data.CFTA.Refinement.DefinitionSpec
import qualified Data.CFTA.Refinement.GroundSpec
import qualified Data.CFTA.Refinement.GuardSpec
import qualified Data.CFTA.Refinement.MinimizeSpec
import qualified Data.CFTA.Refinement.PruneSpec
import qualified Data.CFTA.Refinement.RecognitionSpec
import qualified Data.CFTA.Refinement.RecursiveSpec
import qualified Data.CFTA.Refinement.RefinementRelationSpec
import qualified Data.CFTA.Refinement.SimpleSpec
import qualified Data.CFTA.Refinement.SubstitutionSpec
import qualified Data.CFTA.Refinement.SyntaxSpec
import qualified Data.CFTA.Refinement.TheorySpec
import qualified Data.CFTA.SimpleSpec
import qualified Data.CFTA.SlottedEGraphSpec
import qualified Data.CFTA.SymbolSpec
import qualified Data.CFTA.TermSearchSpec
import qualified Data.CFTA.TermSpec
import qualified Data.CFTASpec

main :: IO ()
main = do
    z3 <- findExecutable "z3"
    case z3 of
        Nothing -> die "The test suite needs the z3 executable on PATH; enter nix-shell or install Z3."
        Just _ -> pure ()
    hspec $ do
        Data.CFTASpec.spec
        Data.CFTA.Internal.UnionFindSpec.spec
        Data.CFTA.EGraphSpec.spec
        Data.CFTA.EGraph.ProofSpec.spec
        Data.CFTA.Equality.ConstraintSpec.spec
        Data.CFTA.Equality.FTASpec.spec
        Data.CFTA.EqualitySpec.spec
        Data.CFTA.TermSpec.spec
        Data.CFTA.TermSearchSpec.spec
        Data.CFTA.Refinement.GuardSpec.spec
        Data.CFTA.Refinement.DefinitionSpec.spec
        Data.CFTA.Refinement.GroundSpec.spec
        Data.CFTA.Refinement.TheorySpec.spec
        Data.CFTA.Refinement.RecognitionSpec.spec
        Data.CFTA.Refinement.SubstitutionSpec.spec
        Data.CFTA.Refinement.RecursiveSpec.spec
        Data.CFTA.Refinement.RefinementRelationSpec.spec
        Data.CFTA.Refinement.PruneSpec.spec
        Data.CFTA.Refinement.MinimizeSpec.spec
        Data.CFTA.Refinement.SyntaxSpec.spec
        Data.CFTA.SymbolSpec.spec
        Data.CFTA.SimpleSpec.spec
        Data.CFTA.SlottedEGraphSpec.spec
        Data.CFTA.Refinement.SimpleSpec.spec
        Data.CFTA.Language.SourceSpec.spec
        Data.CFTA.LanguageSpec.spec
        Data.CFTA.Language.MergeSpec.spec
        Data.CFTA.LoweringSpec.spec
        Data.CFTA.AbstractionSpec.spec
