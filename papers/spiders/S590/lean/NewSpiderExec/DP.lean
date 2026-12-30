import NewSpiderExec.Basic
import NewSpiderExec.HullCore

namespace NewSpider
namespace DP

abbrev Row := Array Nat
abbrev AddRow := Nat → Row → Row
abbrev Projector := Nat → Row → Row

@[inline] def get (a : Row) (t : Nat) := a[t]?.getD 0

/-- The input row is the upper bound for the earlier cuts.
An initial segment of rows for which a hit is impossible can be skipped. -/
def next (proj : Projector) (add : AddRow) (start E h : Nat) (prev : Row) : Row :=
  if h < start then Array.replicate (E+1) 0 else
    add h (if h = start then Array.replicate (E+1) 0 else proj h prev)

def run (proj : Projector) (add : AddRow) (start E : Nat) : Nat → Row
  | 0 => next proj add start E 0 #[]
  | h+1 => next proj add start E (h+1) (run proj add start E h)

/-- Require the two sides to fit the common budget for every excess split.
When one side is empty it has zero excess. -/
def finish (a b : Row) (m E cap : Nat) : Bool :=
  if m ≤ 1 then decide (get a E + get b 0 ≤ cap)
  else (List.range (E+1)).all (fun i => decide (get a i + get b (E-i) ≤ cap))

def verify (proj : Projector) (add : AddRow) (start m E cap : Nat) : Bool :=
  let l := m / 2
  let b := run proj add start E l
  let a := if (m+1)/2 = l then b else next proj add start E (l+1) b
  finish a b m E cap

end DP
end NewSpider
