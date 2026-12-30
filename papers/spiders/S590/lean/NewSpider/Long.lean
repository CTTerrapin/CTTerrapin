import ShortExec.CheckZero
import ShortExec.HalfLong

/-! # Executable checks by number of parts
The number of unknown threes is bounded below by the number of unknown
parts minus their total excess over three.
-/
namespace NewSpider.Scores
def enhanced (C : Comb) (par : Bool) (jump : Nat) (xs : Blocks) (d m cap : Nat) : Bool :=
  if par then testZero C true jump xs d m cap
  else
    let p := params C false xs d m jump
    let extra := if d == 3 then bonus p.L (OneSearch.twos xs) (m-p.E) else 0
    test C false jump xs d m (cap + extra)

def feasible (L z : Nat) : Bool := 3*L ≤ 1170+z && (z != L || 2*L == 1170)

def lengthCheck (test : ZeroSearch.Test) (L : Nat) : Bool :=
  (List.range (L+1)).all (fun z => !feasible L z || ZeroSearch.byPair test L z)

def longBlock (a n : Nat) : Bool :=
  (List.range' a n).all (lengthCheck (fastLong choose))
end NewSpider.Scores
