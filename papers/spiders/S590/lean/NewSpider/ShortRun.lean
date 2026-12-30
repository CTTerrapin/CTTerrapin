import FastExec
import NewSpider.Long

namespace NewSpider.Scores

def lengthCheckFast (test : ZeroSearch.Test) (L : Nat) : Bool :=
  (List.range (L+1)).all (fun z => !feasible L z || ZeroSearch.byPairFast test L z)

def shortBlock (a n : Nat) : Bool :=
  (List.range' a n).all (lengthCheckFast (quickFast choose))

end NewSpider.Scores
