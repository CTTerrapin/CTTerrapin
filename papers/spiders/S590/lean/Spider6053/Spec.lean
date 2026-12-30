import Spider6053.Converse
import Verify6053.Negative

/-!
# Specialization of the formal elementary expansion to three variables

All other positive degrees are sent to zero. With no third part in the
witness, use the next distinct degree, whose target exponent is zero.
-/

namespace Spider6053.Negative
open Spider hiding formal
open MvPolynomial

def third (w : Witness) : Nat := if w.z = 0 then w.k+1 else w.t

noncomputable def spec (w : Witness) (d : Nat) : MvPolynomial (Fin 3) ℤ :=
  if d = 0 then 1 else if d = w.h then X 0 else if d = w.k then X 1
    else if d = third w then X 2 else 0

private theorem spec_var_nonneg (w : Witness) (d : ℕ) (m : Fin 3 →₀ ℕ) :
    0 ≤ coeff m (spec w d) := by
  unfold spec
  split_ifs <;> simp only [X, coeff_monomial, coeff_zero, coeff_one] <;>
    first | exact le_refl _ | split <;> decide

private theorem spec_prod_nonneg (w : Witness) (p : Multiset ℕ) (m : Fin 3 →₀ ℕ) :
    0 ≤ coeff m (p.map (spec w)).prod := by
  induction p using Multiset.induction_on generalizing m with
  | empty =>
    rw [Multiset.map_zero, Multiset.prod_zero, coeff_one]
    split <;> decide
  | cons k p ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, coeff_mul]
    apply Finset.sum_nonneg
    intro x _
    exact mul_nonneg (spec_var_nonneg _ _ _) (ih _)

/-- Substitution sends a positive expansion to a polynomial with nonnegative
coefficients. This implication itself needs no constraints on the witness. -/
theorem spec_nonneg_any {a b : ℕ} (w : Witness) (ha : EPositive a b 2)
    (m : Fin 3 →₀ ℕ) :
    0 ≤ coeff m (ev (spec w) (formal b (a+b+3))) := by
  obtain ⟨A,hA⟩ := symbolic_of_positive a b ha
  have he := congrArg (aeval (spec w)) hA
  simp only [ev, map_list_sum, List.map_map, Function.comp_def, map_mul, map_intCast,
    map_list_prod, aeval_X, map_sum, map_nsmul, map_multiset_prod, Multiset.map_map] at he
  unfold ev
  rw [he, coeff_sum]
  apply Finset.sum_nonneg
  intro μ _
  rw [coeff_smul, nsmul_eq_mul]
  exact mul_nonneg (Int.natCast_nonneg _) (spec_prod_nonneg _ _ _)

/-- In particular this holds for each validated row. -/
theorem spec_nonneg {a b : ℕ} (w : Witness) (_hw : valid w) (ha : EPositive a b 2)
    (m : Fin 3 →₀ ℕ) :
    0 ≤ coeff m (ev (spec w) (formal b (a+b+3))) :=
  spec_nonneg_any w ha m

end Spider6053.Negative
