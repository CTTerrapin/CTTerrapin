import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Exact porous exponential domination on finite rectangular king and slant grids.
The graph has the two axis edges and either both diagonals or the positive diagonal.
All distances and weights are computed without floating point arithmetic. -/
namespace Grid
open Finset
abbrev Pt := ℕ × ℕ
def box (w h : ℕ) : Finset Pt := range w ×ˢ range h

@[simp] theorem mem_box {w h : ℕ} {p : Pt} : p ∈ box w h ↔ p.1 < w ∧ p.2 < h := by
  simp [box]

inductive Kind | king | slant deriving DecidableEq, Repr
open Kind

def gap (i j : ℕ) := i - j + (j - i)

def dist (g : Kind) (p q : Pt) : ℕ :=
  let k := max (gap p.1 q.1) (gap p.2 q.2)
  match g with
  | king => k
  | slant => max k (gap (p.1 + q.2) (p.2 + q.1))

def porous (g : Kind) (w h : ℕ) (D : Finset Pt) : Prop :=
  D ⊆ box w h ∧ ∀ p ∈ box w h, (1 : ℚ) ≤ ∑ q ∈ D, (2 : ℚ) / 2 ^ dist g p q

-- A window has side length 2r+1. The cost is scaled by 2^r.
def points (r d : ℕ) : ℕ := if d ≤ r then 2 * 2 ^ (r-d) else 0

def line (a : ℕ) (p : Pt) := p.1 + a * p.2

def nearEnd (r u i : ℕ) : Bool :=
  (decide (u < r) && i == 0) || (decide (r < u) && i == 2*r)

def localSet (r m a b c : ℕ) (p : Pt) : Finset Pt :=
  (box (2*r+1) (2*r+1)).filter fun q =>
    line a q % m = b ∨
    ((nearEnd r p.1 q.1 || nearEnd r p.2 q.2) = true ∧ (q.1+q.2) % 3 = c)

def Windows (g : Kind) (r m a : ℕ) : Prop :=
  ∀ p ∈ box (2*r+1) (2*r+1), ∀ b ∈ range m, ∀ c ∈ range 3,
    2^r ≤ ∑ q ∈ localSet r m a b c p, points r (dist g p q)

instance (g r m a) : Decidable (Windows g r m a) := by unfold Windows; infer_instance

end Grid
