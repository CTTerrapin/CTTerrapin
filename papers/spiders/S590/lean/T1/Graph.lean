import T1.Transfer
import Census277.Defs

/-!
# A coefficient inequality for triples of arbitrary shortest leg

The first c products in the spider formula are retained. Part sizes are
allowed to be at most c, including 2. Collecting submultisets by weight
gives both the positive and the negative cuts of Section 3.
-/
namespace T1
open Spider Spider6053.Negative
open MvPolynomial

/-- An auxiliary witness for the specialized path recurrence. The entries
in the multiplicity and vertex slots do not constrain the form of the path. -/
private def W (h k : ℕ) : Witness := ⟨0,h,h,1,k,0,0,0⟩

private theorem validW {h k : ℕ} (hh : 2 ≤ h) (hk : h < k) : WellSized (W h k) :=
  ⟨by simpa only [W] using (by omega : 0 < h), hk, Or.inl rfl⟩

private theorem path_exact {h k : ℕ} (hh : 2 ≤ h) (hk : h < k)
    (n i j : ℕ) :
    coeff (exp3 i j 0) (P (W h k) n) =
    if h*i+k*j=n then (path2 Nat.choose h k i j : ℤ) else 0 := by
  have hw := validW hh hk
  rw [pathCoeff_eq_pos _ hw _ (P_step_pos _ hw) n i j 0 (Nat.zero_le _)]
  simp only [W,Nat.mul_zero,add_zero]
  rfl

private theorem product_exact {h k x y n : ℕ} (hh : 2 ≤ h) (hk : h < k)
    (hw : h*x+k*y = n) (d : ℕ) :
    coeff (exp3 x y 0) (P (W h k) d * P (W h k) (n-d)) =
      ∑ j ∈ Finset.range (y+1), ∑ i ∈ Finset.range (x+1),
        if h*i+k*j=d then ((path2 Nat.choose h k i j * path2 Nat.choose h k (x-i) (y-j) : ℕ) : ℤ) else 0 := by
  rw [coeff3_mul]
  simp only [Nat.zero_add, Finset.sum_range_one, Nat.sub_zero]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Nat.mul_le_mul_left h (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  have hj' := Nat.mul_le_mul_left k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  rw [path_exact hh hk, path_exact hh hk]
  by_cases hd : h*i+k*j=d
  · have he : h*(x-i)+k*(y-j)=n-d := by rw [Nat.mul_sub, Nat.mul_sub]; omega
    rw [if_pos hd,if_pos he,if_pos hd,Nat.cast_mul]
  · rw [if_neg hd, zero_mul, if_neg hd]

private theorem hits (b c d : ℕ) (r : ℤ) :
    (∑ t ∈ Finset.range c, if d=b+t+1 then r else 0) =
      if b < d ∧ d ≤ b+c then r else 0 := by
  by_cases hd : b < d ∧ d ≤ b+c
  · rw [if_pos hd, Finset.sum_eq_single_of_mem (d-b-1) (Finset.mem_range.mpr (by omega))]
    · rw [if_pos (by omega)]
    · intro t _ ht
      rw [if_neg (by omega)]
  · rw [if_neg hd]
    apply Finset.sum_eq_zero
    intro t ht
    have := Finset.mem_range.mp ht
    rw [if_neg (by omega)]

private theorem sumCast (n : Nat) (f : Nat → Nat) :
    (((List.range n).map f).sum : ℤ) = ∑ i ∈ Finset.range n, (f i : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, List.sum_append, Finset.sum_range_succ, ih]

private theorem cut_eq {h k x y n : ℕ} (hh : 2 ≤ h) (hk : h < k)
    (hw : h*x+k*y=n) (b c : ℕ) :
    coeff (exp3 x y 0) (∑ t ∈ Finset.range c,
      P (W h k) (b+t+1) * P (W h k) (n-(b+t+1))) =
        (cut Nat.choose b c h k x y : ℤ) := by
  rw [coeff_sum]
  simp only [product_exact hh hk hw, cut, sumCast, Nat.cast_ite, Nat.cast_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  exact hits b c _ _

/-- A two-size negative witness precludes graph e-positivity. The census only
needs c ≥ 2, though the argument works even for shorter legs. -/
theorem graph_ineq {a b c h k x y : ℕ} (he : Spider.EPositive a b c)
    (_hc : 2 ≤ c) (hh : 2 ≤ h) (hk : h < k) (hw : h*x+k*y = a+b+c+1) :
    cut Nat.choose b c h k x y ≤ path2 Nat.choose h k x y + cut Nat.choose 0 c h k x y := by
  have hp := graph_nonneg he (W h k) (exp3 x y 0)
  have hzero := cut_eq hh hk hw 0 c
  simp only [Nat.zero_add] at hzero
  unfold spiderExpr at hp
  rw [coeff_sub, coeff_add, path_exact hh hk, if_pos hw, hzero,
      cut_eq hh hk hw b c, ← Nat.cast_add] at hp
  exact (Nat.cast_le (α := ℤ)).mp (sub_nonneg.mp hp)

end T1
