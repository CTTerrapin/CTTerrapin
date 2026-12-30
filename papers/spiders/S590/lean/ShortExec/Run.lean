import ShortExec.Skip
import ShortExec.ShortCheck
import ShortExec.Grid


namespace NewSpider.Scores

def quick (C : Comb) (par : Bool) (jump : Nat) (xs : Blocks) (d m cap : Nat) : Bool :=
  if par && d == 4 then
    !skipShort (width xs + m) (OneSearch.twos xs) &&
      sTest C Grid.fallback jump xs d m cap
  else testZero C par jump xs d m cap

end NewSpider.Scores
