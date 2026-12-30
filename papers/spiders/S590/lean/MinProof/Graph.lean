import MinProof.Coverage
import T1.Graph
import Mathlib.Data.Nat.Choose.Basic

/-!
# Transfer from the graph chromatic symmetric function

For any e-positive spider, the two-size path inequalities follow from
the graph specialization, including when one multiplicity is zero.
-/
namespace MinProof
open Spider6053.Negative

-- The three Pascal lemmas are localized from Spider6053.Negatives to avoid
-- importing a separate computer-assisted verification of unrelated rows.
private theorem fallback_eq (n k : Nat) : fallback n k = Nat.choose n k := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [fallback, ih, Nat.succ_mul_choose_eq, Nat.mul_div_cancel _ (by omega)]

private theorem size_pascal (width height : Nat) : (pascal width height).size = height+1 := by
  induction height with
  | zero => rfl
  | succ n ih => simp only [pascal, Array.size_push, ih]

theorem binom_pascal (width height : Nat) :
    binom (pascal width height) = Nat.choose := by
  induction height with
  | zero =>
    funext n k
    cases n with
    | zero =>
      by_cases hk : k < width+1
      · cases k <;> simp [pascal, binom, Array.getElem?_ofFn, hk]
      · simp [pascal, binom, Array.getElem?_ofFn, hk, fallback_eq]
    | succ n =>
      rw [binom, Array.getElem?_eq_none (by rw [size_pascal]; omega)]
      exact fallback_eq _ _
  | succ n ih =>
    funext m k
    by_cases e : m = n+1
    · subst m
      rw [binom, pascal, Array.getElem?_push, size_pascal, if_pos rfl]
      simp only [nextRow,Array.getElem?_ofFn]
      by_cases hk : k < width+1
      · rw [dif_pos hk]
        cases k with
        | zero => rfl
        | succ k => simp only [ih, Nat.choose_succ_succ]
      · rw [dif_neg hk]
        exact fallback_eq _ _
    · rw [binom, pascal, Array.getElem?_push, size_pascal, if_neg e]
      exact congrFun (congrFun ih m) k

theorem passes_of_epositive {a b c : Nat} (hc : 3 ≤ c)
    (he : Spider.EPositive a b c) :
    Passes (binom (pascal 585 585)) (a+b+c+1) b c := by
  rw [binom_pascal]
  intro h k x y hh hk hw
  exact T1.graph_ineq he (by omega) hh hk hw

end MinProof
