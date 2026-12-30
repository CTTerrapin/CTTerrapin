import T1.GraphBase

/-!
# Path coefficients with a general smallest part

This is the path transfer from Spider6053.Triple and Spider6053.NegTransfer
under the weaker hypotheses of WellSized. There is no lower bound on the
part sizes other than positivity. The special case of exponent zero for the
third size is used in the two-size census.
-/
namespace T1
open MvPolynomial Spider6053.Negative

private theorem coeff3_spec_pos (w : Witness) (hw : WellSized w) (n x y z : Nat) (hz : z ≤ w.z) :
    coeff (exp3 x y z) (spec w n) =
    if w.h*x+w.k*y+w.t*z=n then
      (((if x=0 ∧ y=0 ∧ z=0 then 1 else 0) +
        (if x=1 ∧ y=0 ∧ z=0 then 1 else 0) +
        (if x=0 ∧ y=1 ∧ z=0 then 1 else 0) +
        (if x=0 ∧ y=0 ∧ z=1 then 1 else 0) : Nat) : ℤ)
    else 0 := by
  obtain ⟨hh,hk,ht⟩ := hw
  have a : (0 : Fin 3 →₀ Nat) = exp3 x y z ↔ x=0 ∧ y=0 ∧ z=0 := by
    rw [eq_comm, ← exp3_eta 0, exp3_inj]; simp
  have b : Finsupp.single (0 : Fin 3) 1 = exp3 x y z ↔ x=1 ∧ y=0 ∧ z=0 := by
    rw [eq_comm, ← exp3_eta (Finsupp.single _ _), exp3_inj]
    simp [Finsupp.single_apply]
  have c : Finsupp.single (1 : Fin 3) 1 = exp3 x y z ↔ x=0 ∧ y=1 ∧ z=0 := by
    rw [eq_comm, ← exp3_eta (Finsupp.single _ _), exp3_inj]
    simp [Finsupp.single_apply]
  have d : Finsupp.single (2 : Fin 3) 1 = exp3 x y z ↔ x=0 ∧ y=0 ∧ z=1 := by
    rw [eq_comm, ← exp3_eta (Finsupp.single _ _), exp3_inj]
    simp [Finsupp.single_apply]
  unfold spec
  simp only [apply_ite (fun p => coeff (exp3 x y z) p), coeff_one, coeff_X',
    coeff_zero, a, b, c, d]
  by_cases ha : x=0 ∧ y=0 ∧ z=0
  · obtain ⟨rfl,rfl,rfl⟩ := ha
    simp [eq_comm]
  by_cases hb : x=1 ∧ y=0 ∧ z=0
  · obtain ⟨rfl,rfl,rfl⟩ := hb
    simp
    split_ifs <;> omega
  by_cases hc : x=0 ∧ y=1 ∧ z=0
  · obtain ⟨rfl,rfl,rfl⟩ := hc
    simp
    split_ifs <;> omega
  by_cases hd : x=0 ∧ y=0 ∧ z=1
  · obtain ⟨rfl,rfl,rfl⟩ := hd
    simp [third, show w.z ≠ 0 by omega]
    split_ifs <;> omega
  simp [ha,hb,hc,hd]

private abbrev Poly := MvPolynomial (Fin 3) ℤ

private theorem coeff_const_mul (d : Fin 3 →₀ Nat) (a : Nat) (p : Poly) :
    coeff d ((a : Poly) * p) = (a : ℤ) * coeff d p := by
  simpa only [map_natCast] using (coeff_C_mul d (a : ℤ) p)

private theorem one_shift (n m d l b o a : Nat) (p : Poly) (x : Fin 3 →₀ Nat)
    (hm : l ≠ 0 → m = o + d) (hb : l ≠ 0 → b = d)
    (hp : d ≤ n → coeff x p =
      (if l=0 then 0 else if o=n-d then (a : ℤ) else 0)) :
    coeff x (if d ≤ n then ((d-1 : Nat) : Poly) * p else 0) =
      if m=n then (((b-1)*(if l=0 then 0 else a) : Nat) : ℤ) else 0 := by
  by_cases h : d ≤ n
  · rw [if_pos h,coeff_const_mul,hp h]
    by_cases hl : l = 0
    · simp [hl]
    · have he : o=n-d ↔ m=n := by have := hm hl; omega
      simp only [if_neg hl, he, hb hl, Nat.cast_mul]
      split <;> simp
  · rw [if_neg h,coeff_zero]
    by_cases hl : l = 0
    · simp [hl]
    · have hne : m ≠ n := by have := hm hl; omega
      rw [if_neg hne]

/-- Any sequence satisfying the specialized path recurrence has precisely
the coefficients used by the arithmetic verifier. -/
theorem pathCoeff_eq_pos (w : Witness) (hw : WellSized w) (p : Nat → Poly)
    (hp : ∀ n, p n = spec w n +
      (if w.h ≤ n then ((w.h-1 : Nat) : Poly) * (X 0 * p (n-w.h)) else 0) +
      (if w.k ≤ n then ((w.k-1 : Nat) : Poly) * (X 1 * p (n-w.k)) else 0) +
      (if third w ≤ n then ((third w-1 : Nat) : Poly) * (X 2 * p (n-third w)) else 0))
    (n x y z : Nat) (hz : z ≤ w.z) :
    coeff (exp3 x y z) (p n) =
      if w.h*x+w.k*y+w.t*z=n then (pathCoeff Nat.choose w x y z : ℤ) else 0 := by
  induction n using Nat.strong_induction_on generalizing x y z with
  | h n ih =>
    have hh := hw.1
    have hk := hw.2.1
    have ht : 0 < third w := by
      have := hw.2.2
      unfold third
      split <;> omega
    let m := w.h*x+w.k*y+w.t*z
    have ha := one_shift n m w.h x w.h (w.h*(x-1)+w.k*y+w.t*z)
      (pathCoeff Nat.choose w (x-1) y z) (X 0 * p (n-w.h)) (exp3 x y z)
      (by intro hx; unfold m; cases x <;> simp [Nat.mul_succ] <;> omega)
      (fun _ => rfl) (by
        intro h
        rw [coeff3_X₀, ih (n-w.h) (by omega) _ _ _ hz])
    have hb := one_shift n m w.k y w.k (w.h*x+w.k*(y-1)+w.t*z)
      (pathCoeff Nat.choose w x (y-1) z) (X 1 * p (n-w.k)) (exp3 x y z)
      (by intro hy; unfold m; cases y <;> simp [Nat.mul_succ] <;> omega)
      (fun _ => rfl) (by
        intro h
        rw [coeff3_X₁, ih (n-w.k) (by omega) _ _ _ hz])
    have he : z ≠ 0 → w.t = third w := by
      intro h
      simp [third, show w.z ≠ 0 by omega]
    have hc := one_shift n m (third w) z w.t (w.h*x+w.k*y+w.t*(z-1))
      (pathCoeff Nat.choose w x y (z-1)) (X 2 * p (n-third w)) (exp3 x y z)
      (by
        intro h
        rw [← he h]
        unfold m
        cases z <;> simp [Nat.mul_succ] <;> omega)
      he (by
        intro h
        rw [coeff3_X₂, ih (n-third w) (by omega) x y (z-1) (by omega)])
    rw [hp n,coeff_add,coeff_add,coeff_add,ha,hb,hc,coeff3_spec_pos w hw n x y z hz]
    unfold m
    by_cases h : w.h*x+w.k*y+w.t*z=n
    · simp only [if_pos h]
      rw [pathCoeff_step w x y z]
      simp only [Nat.cast_add]
    · simp only [if_neg h, add_zero]

end T1
