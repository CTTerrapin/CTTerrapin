import SpiderCalc.Terms
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Spider
variable {R : Type*} [CommRing R]

/-- Evaluate a list of signed elementary monomials at a sequence of ring elements. -/
def ev (e : Nat → R) (ts : Terms) : R :=
  (ts.map fun t => (t.2 : R) * (t.1.map e).prod).sum

end Spider
