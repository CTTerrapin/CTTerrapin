import NewSpiderExec.Full

/-!
# Parity calculation with a hypergeometric terminal bound

A group has m unknowns and E total excess units before parity splitting.
A possible number q of odd excesses leaves B = (E-q)/2 pairs of units.
For each choice of i odd excesses among the k first labels, maximize
over the distribution of the B pairs, then sum using the exact number
of labelled choices. Comparing before division eliminates roundoff.
-/
namespace NewSpider.Short
open DP Full

abbrev Choose := Nat → Nat → Nat

def best (a b : Row) (B : Nat) : Nat :=
  (List.range (B+1)).foldl (fun mx t => max mx (get a t + get b (B-t))) 0

def top (a b : Layer) (q B i : Nat) : Nat :=
  best (col a i) (col b (q-i)) B

def total (C : Choose) (a b : Layer) (m k q B : Nat) : Nat :=
  ((List.range (k+1)).map (fun i =>
    let w := C q i * C (m-q) (k-i)
    if w = 0 then 0 else w * top a b q B i)).sum

def layers (R : Reward) (start m E : Nat) : Layer × Layer :=
  let l := m/2
  let b := Full.run R start E l
  let a := if (m+1)/2 = l then b
           else if l+1 < start then #[] else layer (R (l+1)) b start E (l+1)
  (a,b)

def verify (C : Choose) (R : Reward) (start m E cap : Nat)
    (fallback : Nat → Bool) : Bool :=
  let p := layers R start m E
  let k := (m+1)/2
  let bound := C m k * cap
  (List.range (min m E + 1)).all fun q =>
    let B := (E-q)/2
    q+2*B != E || decide (total C p.1 p.2 m k q B ≤ bound) || fallback q

end NewSpider.Short
