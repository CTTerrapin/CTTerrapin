import NewSpiderExec.HullCore

/-!
# Exact upper envelope for two deletion types

The two stacks separately describe the odd and even deletion rows. Starting
at their right endpoints, reduce the weighted abscissa by t. Follow whichever
leftward edge has the greater gain per unit distance, comparing by cross
multiplication. The two rows have a common supporting slope at the stopping
point. The fuel bound is one plus the sum of the two endpoint indices.
-/
namespace NewSpider
namespace Parity
open Hull

@[inline] def chooseA (a b : Array Nat) (y : Nat) (ys : List Nat)
    (v : Nat) (vs : List Nat) : Bool :=
  match ys, vs with
  | [], _ => false
  | _, [] => true
  | x::_, u::_ =>
    decide (ordinate a y * (v-u) + ordinate b u * (y-x) ≤
      ordinate b v * (y-x) + ordinate a x * (v-u))

@[inline] def halt (a b : Array Nat) (o e r x y v : Nat) : Nat :=
  let d := y-x
  let mass := (o+e)*d
  ((o*d-r)*ordinate a y + r*ordinate a x + e*d*ordinate b v + mass - 1) / mass

@[inline] def initial (a b : Array Nat) (o e : Nat) : Nat :=
  (o*ordinate a 0 + e*ordinate b 0 + (o+e) - 1) / (o+e)

def seek (a b : Array Nat) (o e : Nat) :
    Nat → Nat → Nat → List Nat → Nat → List Nat → Nat
  | 0, _, _, _, _, _ => 0
  | fuel+1, r, y, ys, v, vs =>
    if ys.isEmpty && vs.isEmpty then initial a b o e
    else if chooseA a b y ys v vs then
      let x := ys.headD 0
      if r ≤ o*(y-x) then halt a b o e r x y v
      else seek a b o e fuel (r-o*(y-x)) x ys.tail v vs
    else
      let u := vs.headD 0
      if r ≤ e*(v-u) then halt b a e o r u v y
      else seek a b o e fuel (r-e*(v-u)) y ys u vs.tail

def loop (a b : Array Nat) (o e : Nat) :
    Nat → List Nat → List Nat → Array Nat → Array Nat
  | 0, _, _, out => out
  | n+1, xs, us, out =>
    let t := out.size
    let ys := insert a t xs
    let vs := insert b t us
    let value := seek a b o e (t+t+1) t t ys.tail t vs.tail
    loop a b o e n ys vs (out.push value)

end Parity

/-- One row, for o odd and e even labels. Missing entries read as zero. -/
def mix (o e n : Nat) (a b : Array Nat) : Array Nat :=
  Parity.loop a b o e n [] [] (Array.mkEmpty n)

end NewSpider
