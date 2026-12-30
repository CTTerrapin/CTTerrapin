import Spider6053.Spec

namespace Spider6053.Negative
open MvPolynomial

noncomputable def exp3 (x y z : Nat) : Fin 3 →₀ Nat :=
  Finsupp.equivFunOnFinite.symm ![x,y,z]

@[simp] theorem exp3_zero (x y z : Nat) : exp3 x y z 0 = x := rfl
@[simp] theorem exp3_one (x y z : Nat) : exp3 x y z 1 = y := rfl
@[simp] theorem exp3_two (x y z : Nat) : exp3 x y z 2 = z := rfl

theorem exp3_eta (d : Fin 3 →₀ Nat) : exp3 (d 0) (d 1) (d 2) = d := by
  ext i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi with rfl | rfl | rfl <;> rfl

theorem exp3_inj {x y z i j r : Nat} :
    exp3 x y z = exp3 i j r ↔ x = i ∧ y = j ∧ z = r := by
  constructor
  · intro h
    exact ⟨DFunLike.congr_fun h 0, DFunLike.congr_fun h 1, DFunLike.congr_fun h 2⟩
  · rintro ⟨rfl,rfl,rfl⟩
    rfl

/-- Convolution over a three-dimensional box of exponents. -/
theorem coeff3_mul (P Q : MvPolynomial (Fin 3) ℤ) (x y z : Nat) :
    MvPolynomial.coeff (exp3 x y z) (P * Q) =
    ∑ r ∈ Finset.range (z+1), ∑ j ∈ Finset.range (y+1), ∑ i ∈ Finset.range (x+1),
    MvPolynomial.coeff (exp3 i j r) P *
    MvPolynomial.coeff (exp3 (x-i) (y-j) (z-r)) Q := by
  rw [MvPolynomial.coeff_mul, ← Finset.sum_product', ← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun a _ =>
    (exp3 a.2 a.1.2 a.1.1, exp3 (x-a.2) (y-a.1.2) (z-a.1.1))) ?_ ?_ ?_ ?_
  · rintro ⟨⟨r,j⟩,i⟩ ha
    simp only [Finset.mem_product,Finset.mem_range] at ha
    apply Finset.mem_antidiagonal.mpr
    ext d
    have hd : d = 0 ∨ d = 1 ∨ d = 2 := by omega
    rcases hd with rfl | rfl | rfl <;> simp only [Finsupp.add_apply,exp3_zero,
      exp3_one,exp3_two] <;> omega
  · rintro ⟨⟨r,j⟩,i⟩ _ ⟨⟨r',j'⟩,i'⟩ _ h
    obtain ⟨rfl,rfl,rfl⟩ := exp3_inj.mp (Prod.mk.inj h).1
    rfl
  · rintro ⟨d,e⟩ ha
    have he : d + e = exp3 x y z := Finset.mem_antidiagonal.mp ha
    have hx : d 0 + e 0 = x := DFunLike.congr_fun he 0
    have hy : d 1 + e 1 = y := DFunLike.congr_fun he 1
    have hz : d 2 + e 2 = z := DFunLike.congr_fun he 2
    refine ⟨((d 2, d 1),d 0), ?_, ?_⟩
    · simp only [Finset.mem_product,Finset.mem_range]
      omega
    · simp only [show x - d 0 = e 0 by omega, show y - d 1 = e 1 by omega,
        show z - d 2 = e 2 by omega,exp3_eta]
  · intros
    rfl

theorem coeff3_X₀ (P : MvPolynomial (Fin 3) ℤ) (x y z : Nat) :
    coeff (exp3 x y z) (X 0 * P) = if x = 0 then 0 else coeff (exp3 (x-1) y z) P := by
  rw [coeff_X_mul', ← exp3_eta (exp3 x y z - _)]
  simp [Finsupp.mem_support_iff, Finsupp.sub_apply, Finsupp.single_apply]

theorem coeff3_X₁ (P : MvPolynomial (Fin 3) ℤ) (x y z : Nat) :
    coeff (exp3 x y z) (X 1 * P) = if y = 0 then 0 else coeff (exp3 x (y-1) z) P := by
  rw [coeff_X_mul', ← exp3_eta (exp3 x y z - _)]
  simp [Finsupp.mem_support_iff, Finsupp.sub_apply, Finsupp.single_apply]

theorem coeff3_X₂ (P : MvPolynomial (Fin 3) ℤ) (x y z : Nat) :
    coeff (exp3 x y z) (X 2 * P) = if z = 0 then 0 else coeff (exp3 x y (z-1)) P := by
  rw [coeff_X_mul', ← exp3_eta (exp3 x y z - _)]
  simp [Finsupp.mem_support_iff, Finsupp.sub_apply, Finsupp.single_apply]

theorem coeff3_spec (w : Witness) (hw : valid w) (n x y z : Nat) (hz : z ≤ w.z) :
    coeff (exp3 x y z) (spec w n) =
    if w.h*x+w.k*y+w.t*z=n then
      (((if x=0 ∧ y=0 ∧ z=0 then 1 else 0) +
        (if x=1 ∧ y=0 ∧ z=0 then 1 else 0) +
        (if x=0 ∧ y=1 ∧ z=0 then 1 else 0) +
        (if x=0 ∧ y=0 ∧ z=1 then 1 else 0) : Nat) : ℤ)
    else 0 := by
  obtain ⟨hh,_,hk,ht,_⟩ := hw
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

end Spider6053.Negative
