import ShortExec.ShortCheck

/-!
# Fast parity check for minimum part three

Truncate the two-colour table at the middle. The number q of odd excesses
fixes the remaining number B of two-unit increments, so at least m-q-B
unknown labels have size three. Their bonus belongs inside the test for q.
If this estimate is inconclusive, try the full parity recurrence.
-/
namespace NewSpider.Scores

def variableLimit (C : Comb) (R : Full.Reward) (start m E : Nat)
    (limit : Nat → Nat → Nat) : Bool :=
  let p := Short.layers R start m E
  let k := (m+1)/2
  let den := C m k
  (List.range (min m E + 1)).all fun q =>
    let B := (E-q)/2
    q+2*B != E || decide
      (Short.total C p.1 p.2 m k q B ≤ den * limit q B)

def halfLong (C : Comb) (jump : Nat) (xs : Blocks) (m cap : Nat) : Bool :=
  let p := params C false xs 3 m jump
  let qs := picks C 593 xs
  variableLimit C (halfRow p qs) (first p) m p.E
    (fun q B => 2*(cap + bonus p.L (OneSearch.twos xs) (m-q-B)))

def fastLong (C : Comb) (par : Bool) (jump : Nat) (xs : Blocks)
    (d m cap : Nat) : Bool :=
  (par && d == 3 && halfLong C jump xs m cap) ||
    (if par then testZero C true jump xs d m cap
     else
       let p := params C false xs d m jump
       let extra := if d == 3 then bonus p.L (OneSearch.twos xs) (m-p.E) else 0
       test C false jump xs d m (cap + extra))

end NewSpider.Scores
