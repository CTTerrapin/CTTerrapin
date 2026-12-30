import NewSpiderExec.Rows
import NewSpiderExec.Single
namespace NewSpider.OneSearch

def block (l n : Nat) : Bool :=
  (List.range' l n).all (byLength (Scores.test Scores.choose true 1))
end NewSpider.OneSearch
