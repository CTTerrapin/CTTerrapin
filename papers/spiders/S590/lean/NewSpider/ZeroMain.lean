import NewSpider.ZeroDelete
import NewSpider.ZeroCost

/-!
# Sufficient bound for a split with optional hidden threes

The fixed and unknown lists may both contain threes. Only the unknown
ones are reduced from mark 3/2 to 4/3. Their contribution is paid from
the budget by the deletion estimate.
-/
namespace NewSpider.Zero
open G45

theorem target_complement {s t : ℕ} (h : s+t=1170) : target s ↔ target t := by
  unfold target
  omega

theorem split_cost {X Y I J U V : List ℕ} (hs : ∀ d ∈ X++Y, 2 ≤ d)
    (hw : (X++Y).sum = 1170) (hX : (I,J) ∈ cuts X) (hY : (U,V) ∈ cuts Y)
    (g : List ℕ → List ℕ → ℚ) (hg : capped I U ≤ g I U ∧ capped J V ≤ g J V) :
    cost (X++Y) (I++U) (J++V) ≤ charge g I J U V +
      1/6 * (debit I J U V + debit J I V U) := by
  have hp := cut_mix hX hY
  have he := hp.sum_eq.trans hw
  simp only [List.sum_append] at he
  have ht := target_complement he
  simp only [cost,List.sum_append,charge,debit,← ht]
  by_cases h : target (I.sum+U.sum)
  · rw [if_pos h,if_pos h,if_pos h,if_pos h]
    have hu : ∀ d ∈ I++U, 2 ≤ d :=
      fun d hd => hs d (hp.mem_iff.mp (List.mem_append.mpr (.inl hd)))
    have hv : ∀ d ∈ J++V, 2 ≤ d :=
      fun d hd => hs d (hp.mem_iff.mp (List.mem_append.mpr (.inr hd)))
    obtain ⟨hl,hr⟩ := target_lengths hp hw (by rw [List.sum_append]; exact h)
    obtain ⟨h₁,h₂⟩ := cap_bounds I U hu
    obtain ⟨h₃,h₄⟩ := cap_bounds J V hv
    have hh := F_lipschitz hl hr h₁ h₃ (mean_bounds _ hu).2 (mean_bounds _ hv).2 h₂ h₄
    have hm := F_mono hl hr (lt_of_lt_of_le zero_lt_one h₁) (lt_of_lt_of_le zero_lt_one h₃)
      hg.1 hg.2
    rw [cost_eq hp hl hr]
    rw [List.length_append,List.length_append] at hh hm ⊢
    unfold capped at hh hm
    linarith only [hh,hm]
  · simp [h]

theorem mass_cost_le (X Y : List ℕ) (hs : ∀ d ∈ X++Y, 2 ≤ d)
    (hw : (X++Y).sum = 1170) (g : List ℕ → List ℕ → ℚ)
    (hg : ∀ I J U V, (I,J) ∈ cuts X → (U,V) ∈ cuts Y →
      capped I U ≤ g I U ∧ capped J V ≤ g J V) :
    mass (X++Y) (cost (X++Y)) ≤ splitMass X Y (charge g) +
      1/6 * (splitMass X Y debit + splitMass X Y debit) := by
  conv => rhs; rhs; rhs; rhs; rw [splitMass_symm]
  rw [mass_append,← splitMass_add,← splitMass_mul,← splitMass_add]
  apply splitMass_le
  intro I J U V hx hy
  exact split_cost hs hw hx hy g (hg I J U V hx hy)

theorem nonneg_capped (X Y : List ℕ) (hs : ∀ d ∈ X++Y, 2 ≤ d)
    (hw : (X++Y).sum = 1170) (hl : 2 ≤ (X++Y).length) (g : List ℕ → List ℕ → ℚ)
    (hg : ∀ I J U V, (I,J) ∈ cuts X → (U,V) ∈ cuts Y →
      capped I U ≤ g I U ∧ capped J V ≤ g J V)
    (hscore : splitMass X Y (charge g) ≤ threshold (X++Y).length
      ((X++Y).count 2) ((X++Y).count 3) (Y.count 3) (A (X++Y))) :
    0 ≤ balance (X++Y) := by
  apply nonneg _ hs hw hl
  apply (mass_cost_le X Y hs hw g hg).trans
  have hh := debit_bound X Y hs hl
  unfold threshold at hscore
  rw [div_mul_eq_div_div,div_right_comm,mul_comm _ ((Y.count 3):ℚ)] at hscore
  linarith only [hscore,hh]

end NewSpider.Zero
