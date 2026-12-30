import Spider6053.Triple

/-! Conversion from three-variable convolution to the executable two-loop
sum. The smallest part has positive weight, so its exponent is forced. -/

namespace Spider6053.Negative
open MvPolynomial

private theorem sumCast (n : Nat) (f : Nat → Nat) :
    (((List.range n).map f).sum : ℤ) = ∑ i ∈ Finset.range n, (f i : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, List.sum_append, Finset.sum_range_succ, ih]

theorem productCoeff_eq (w : Witness) (hw : valid w) (p : Nat → MvPolynomial (Fin 3) ℤ)
    (hp : ∀ n x y z : Nat, z ≤ w.z → coeff (exp3 x y z) (p n) =
      if w.h*x+w.k*y+w.t*z=n then (pathCoeff Nat.choose w x y z : ℤ) else 0)
    (s : Nat) :
    coeff (exp3 w.x w.y w.z) (p s * p (w.n-s)) = (productCoeff Nat.choose w s : ℤ) := by
  have hh : 0 < w.h := lt_of_lt_of_le (by decide : 0 < 3) hw.1
  have hw' := hw.2.2.2.2
  rw [coeff3_mul]
  simp only [productCoeff, sumCast]
  apply Finset.sum_congr rfl
  intro r hr
  have hr' : r ≤ w.z := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ w.y := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  let i := (s - w.k*j - w.t*r) / w.h
  have unique (a : Nat) (ha : w.h*a + w.k*j + w.t*r = s) : a = i := by
    unfold i
    rw [show s - w.k*j - w.t*r = w.h*a by omega, Nat.mul_div_cancel_left _ hh]
  by_cases h : i ≤ w.x ∧ w.h*i + w.k*j + w.t*r = s
  · rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr h.1))]
    · have rest : w.h*(w.x-i)+w.k*(w.y-j)+w.t*(w.z-r) = w.n-s := by
        rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_sub]
        have := Nat.mul_le_mul_left w.h h.1
        have := Nat.mul_le_mul_left w.k hj'
        have := Nat.mul_le_mul_left w.t hr'
        omega
      rw [hp _ _ _ _ hr', hp _ _ _ _ (Nat.sub_le _ _), if_pos h.2, if_pos rest,
        if_pos h, Nat.cast_mul]
    · intro a _ ha
      rw [hp _ _ _ _ hr', if_neg (fun e => ha (unique _ e)), zero_mul]
  · rw [if_neg h, Nat.cast_zero]
    apply Finset.sum_eq_zero
    intro a ha
    have hn : w.h*a+w.k*j+w.t*r ≠ s := by
      intro he
      have hi := unique _ he
      subst a
      exact h ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp ha),he⟩
    rw [hp _ _ _ _ hr',if_neg hn,zero_mul]

end Spider6053.Negative
