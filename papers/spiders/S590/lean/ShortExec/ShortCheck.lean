import ShortExec.Short
import ShortExec.CheckZero

/-! # Half parity test with a separate check for unresolved odd counts -/
namespace NewSpider.Scores

abbrev Fallback := Comb → Full.Reward → Nat → Nat → Nat → Nat → Bool

def halfRow (p : Params) (qs : List Pick) (h : Nat) : DP.Row :=
  if 2*h > p.m then #[] else addRow p qs h (Array.replicate (p.E+1) 0)

def sTest (C : Comb) (fallback : Fallback) (jump : Nat) (xs : Blocks) (d m cap : Nat) : Bool :=
  let p := params C false xs d m jump
  let qs := picks C 593 xs
  Short.verify C (halfRow p qs) (first p) m p.E (2*cap)
    (fallback C (fullRow p qs) m p.E cap)

end NewSpider.Scores
