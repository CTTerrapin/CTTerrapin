import NewSpider.OneMark

/-! # Exact normalization of the three negative products -/
namespace S590.One
open G45 G45.Norm NewSpider

def spanHits (M : List ℕ) : ℚ :=
  mass M (fun U _ => if 576 ≤ U.sum ∧ U.sum ≤ 576+3 then 1 else 0)

def penalty (M : List ℕ) : ℚ :=
  spanHits M + Q M +
    mass M (fun U V => (A V - 1) * window 576 0 U V) +
    mass M (fun U V => (A U - 1) * window 577 0 U V)

theorem deductions (M : List ℕ) (hM : ∀ d ∈ M, 2 ≤ d) :
    cut 577 (1::M) + cut 578 (1::M) + cut 579 (1::M) = H M * penalty M := by
  have hc (s : ℕ) : cut s (1::M) = H M * ((cuts M).map (fee 1 s)).sum :=
    cut_eq path0 path1 M hM 1 s (by decide)
  rw [hc,hc,hc,← mul_add,← mul_add]
  apply congrArg (H M * ·)
  unfold penalty spanHits Q mass
  simp only [← List.sum_map_add]
  apply sum_match
  intro q hq
  have hl := (perm_cut M q hq).length_eq
  rw [List.length_append] at hl
  simp only [fee,Nat.one_ne_zero,ite_false,hl,window,Nat.zero_add]
  have cases' : q.1.sum < 576 ∨ q.1.sum = 576 ∨ q.1.sum = 577 ∨ q.1.sum = 578 ∨
      q.1.sum = 579 ∨ 579 < q.1.sum := by omega
  rcases cases' with h|h|h|h|h|h
  · simp [show 1 + q.1.sum ≠ 577 by omega,show 1 + q.1.sum ≠ 578 by omega,
        show 1 + q.1.sum ≠ 579 by omega,show q.1.sum ≠ 577 by omega,show q.1.sum ≠ 578 by omega,
        show q.1.sum ≠ 579 by omega,show ¬ 576 ≤ q.1.sum by omega,show ¬ 577 ≤ q.1.sum by omega]
  · norm_num [h]; ring
  · norm_num [h]; ring
  · norm_num [h]; ring
  · norm_num [h]; ring
  · simp [show 1 + q.1.sum ≠ 577 by omega,show 1 + q.1.sum ≠ 578 by omega,
        show 1 + q.1.sum ≠ 579 by omega,show q.1.sum ≠ 577 by omega,show q.1.sum ≠ 578 by omega,
        show q.1.sum ≠ 579 by omega,show ¬ q.1.sum ≤ 578 by omega,show ¬ q.1.sum ≤ 579 by omega]

theorem positive (M : List ℕ) (hM : ∀ d ∈ M, 2 ≤ d) (hw : M.sum = 1169) :
    pathD (1::M) + cut 1 (1::M) + cut 2 (1::M) + cut 3 (1::M) = H M * gain M := by
  by_cases h : 2 ≤ M.length
  · exact pos_terms M hM h
  have hl : M.length = 1 := by
    have hh : M.length ≠ 0 := by intro hm; simp [List.length_eq_zero_iff.mp hm] at hw
    omega
  obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp hl
  rw [List.sum_singleton] at hw
  subst x
  have hc (s : ℕ) : cut s (1::[1169]) = H [1169] * ((cuts [1169]).map (fee 1 s)).sum :=
    cut_eq path0 path1 [1169] hM 1 s (by decide)
  rw [path1 _ hM,hc,hc,hc]
  norm_num [gain,fee,cuts,List.count_cons]
  ring

theorem symmetric_Q (M : List ℕ) (hw : M.sum = 1169) :
    mass M (fun U _ => if U.sum = 577 ∨ U.sum = 578 ∨ U.sum = 591 ∨ U.sum = 592
      then 1 else 0) = 2 * Q M := by
  let f := fun U _V : List ℕ => if U.sum = 577 ∨ U.sum = 578 then (1:ℚ) else 0
  change _ = 2 * mass M f
  rw [two_mul]
  conv => rhs; rhs; rw [mass_symm]
  rw [← mass_add]
  apply mass_congr
  intro U V h
  have he : U.sum + V.sum = M.sum := List.sum_append.symm.trans (cuts_perm h).sum_eq
  unfold f
  split_ifs <;> first | omega | norm_num

end S590.One
