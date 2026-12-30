import NewSpiderExec.DP
import NewSpiderExec.Parity

/-!
# Full-length parity deletion table

At prefix length h, the parity count e ranges from 0 through min(h,E).
The residual coordinate t represents excess e+2t. When one deletion type
is absent its input row is immaterial. The transition is checked against
both supporting lines even in these boundary cases.
-/
namespace NewSpider.Full
open DP

abbrev Layer := Array Row
abbrev Reward := Nat → Row
abbrev Limit := Nat → Nat → Nat

@[inline] def col (p : Layer) (e : Nat) : Row := p[e]?.getD #[]

def carry (prev : Layer) (start h E e : Nat) : Row :=
  let n := (E-e)/2 + 1
  if h = start then Array.replicate n 0
  else mix (h-e) e n (col prev e) (col prev (e-1))

@[inline] def inject (r : Row) (e : Nat) (p : Row) : Row :=
  if r.isEmpty then p else p.mapIdx fun t u => get r (e+2*t) + u

def layer (r : Row) (prev : Layer) (start E h : Nat) : Layer :=
  Array.ofFn fun e : Fin (min h E + 1) =>
    inject r e.val (carry prev start h E e.val)

def run (R : Reward) (start E : Nat) : Nat → Layer
  | 0 => if 0 < start then #[] else layer (R 0) #[] start E 0
  | h+1 =>
    if h+1 < start then #[]
    else layer (R (h+1)) (run R start E h) start E (h+1)

/-- The final excess equals E. Only rows with that parity can occur. -/
def verify (R : Reward) (start m E : Nat) (cap : Limit) : Bool :=
  let p := run R start E m
  (List.range (min m E + 1)).all fun e =>
    let t := (E-e)/2
    e+2*t != E || decide (get (col p e) t ≤ cap e t)

end NewSpider.Full
