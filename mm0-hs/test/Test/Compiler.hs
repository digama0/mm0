module Test.Compiler where

import Test.Tasty
import Test.Tasty.HUnit
import qualified Data.Text as T
import MM0.Compiler.AST
import MM0.Compiler.Parser
import MM0.Compiler.Print (alphanumber)
import MM0.Compiler.Source

compilerTests :: TestTree
compilerTests = testGroup "Compiler" [alphanumberTests, parserTests]

alphanumberTests :: TestTree
alphanumberTests = testGroup "alphanumber" $
  map (\(a, b) -> testCase (show a ++ " -> " ++ T.unpack b) $ alphanumber a @?= b)
    [(0, "a"), (1, "b"), (25, "z"), (26, "aa"), (26*2-1, "az"),
     (26*2, "ba"), (26*27-1, "zz"), (26*27, "aaa"), (26*27+1, "aab")]

parserTests :: TestTree
parserTests = testGroup "Parser" [
  testCase "parse (foo bar)" $ do
    let (res, warnings) = runParserAt (mkSource "(foo bar)  ") 0 ((,) <$> sexpr <*> position)
    length warnings @?= 0
    case res of
      Right (SExpr sp (SList [SExpr sp1 (SAtom a), SExpr sp2 (SAtom b)]), end) ->
        (sp, sp1, a, sp2, b, end) @?= (Span 0 9, Span 1 4, "foo", Span 5 8, "bar", 11)
      _ -> assertFailure "unexpected result" ]
