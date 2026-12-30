import NewSpider.OneCosts
import NewSpider.TwoWindow

/-! # Reduction of all singleton coefficients to one probability bound -/
namespace S590.One
open G45 NewSpider

/-- Two overlapping double-hit events require disjoint shortened prefixes. -/
theorem extras_bound (M : List ℕ) (hM : ∀ d ∈ M, 2 ≤ d) :
    mass M (extra 576 0) + mass M (extra 577 0) ≤ (M.count 2 : ℚ) / M.length := by
  rw [← mass_add]
  refine le_trans (le_of_eq ?_) (mass_next M hM 576 2)
  apply mass_congr
  intro U V _
  simp only [extra,Nat.zero_add]
  split_ifs <;> first | omega | ring1

theorem penalty_le (M : List ℕ) (hM : ∀ d ∈ M, 2 ≤ d) (hw : M.sum = 1169)
    (hq : Q M ≤ budget M) : penalty M ≤ gain M := by
  have hh : spanHits M ≤ 1 + (M.count 2 : ℚ) / M.length + (M.count 3 : ℚ) / M.length :=
    mass_four M hM 576
  rw [penalty,gain_eq M hM]
  linarith only [hh,hq,suffix_bound M hM hw,mark_bound M hM 577 (by decide),extras_bound M hM]

theorem nonneg (M : List ℕ) (hs : ∀ d ∈ M, 2 ≤ d) (hw : M.sum = 1169)
    (hq : Q M ≤ budget M) :
    0 ≤ pathD (1::M) + cut 1 (1::M) + cut 2 (1::M) + cut 3 (1::M) -
      cut 577 (1::M) - cut 578 (1::M) - cut 579 (1::M) := by
  rw [sub_sub,sub_sub,positive M hs hw,← add_assoc (cut 577 (1::M)),deductions M hs,← mul_sub]
  exact mul_nonneg (H_pos M hs).le (sub_nonneg.mpr (penalty_le M hs hw hq))

end S590.One
