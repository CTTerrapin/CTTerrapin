import NewSpider.OneBase
import NewSpider.TwoCuts

/-! # Bounding the extra cost of the two endpoint marks

The first mark in a random prefix has mean A on the subset. Conditional on
the first label, a length-three target interval gives at most one hit plus
the event of a hit at the lower endpoint followed by a two. Weighting the
first hit by the reciprocal part of the mark costs A(M)-1. The extra hit
costs at most one. Reversal supplies the corresponding suffix estimate.
-/
namespace S590.One
open G45 G45.Norm NewSpider

def window (b k : ℕ) (U _V : List ℕ) : ℚ :=
  if b ≤ k + U.sum ∧ k + U.sum ≤ b + 2 then 1 else 0

def extra (b k : ℕ) (U V : List ℕ) : ℚ :=
  if k + U.sum = b then (V.count 2 : ℚ) / V.length else 0

theorem extra_nonneg (M : List ℕ) (b k : ℕ) : 0 ≤ mass M (extra b k) := by
  unfold mass
  apply List.sum_nonneg
  intro x hx
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hx
  unfold extra
  apply div_nonneg _ (by positivity)
  split
  · exact div_nonneg (by positivity) (by positivity)
  · exact le_rfl

theorem window_eq (M : List ℕ) (hM : ∀ d ∈ M, 2 ≤ d) (b : ℕ) :
    mass M (window b b) = 1 + mass M (extra b b) := by
  have he : mass M (extra b b) = (M.count 2 : ℚ) / M.length := by
    unfold mass
    rw [← sum_pick_zero M hM ((M.count 2 : ℚ) / M.length)]
    apply sum_match
    intro q hq
    by_cases he : q.1.sum = 0
    · have hu := eq_nil _ (cut_bound hM q hq).1 (by omega)
      have hp := perm_cut M q hq
      rw [hu,List.nil_append] at hp
      simp [extra,hu,hp.count_eq,hp.length_eq]
    · simp [extra,he]
  rw [he,mass,← sum_pick_zero M hM 1,show (M.count 2 : ℚ) / M.length =
      (M.count 2 : ℚ) * (1 / M.length) by ring,
    ← sum_pick_two M hM, ← List.sum_map_add]
  apply sum_match
  intro q hq
  by_cases h : q.1.sum = 2
  · simp [window,eq_two _ (cut_bound hM q hq).1 h]
  by_cases hl : q.1.sum < 2
  · simp [window,eq_nil _ (cut_bound hM q hq).1 hl]
  · have hn : b + q.1.sum > b + 2 := by omega
    simp [window,not_le.mpr hn,h,show q.1.sum ≠ 0 by omega]

theorem window_past (M : List ℕ) (hM : ∀ d ∈ M, 2 ≤ d) (b k : ℕ) (hk : b < k) :
    mass M (window b k) ≤ 1 := by
  rw [mass,← sum_pick_zero M hM 1]
  apply List.sum_le_sum
  intro q hq
  by_cases hl : q.1.sum < 2
  · simp [window,eq_nil _ (cut_bound hM q hq).1 hl]
    split <;> norm_num
  · have hn : k + q.1.sum > b + 2 := by omega
    simp [window,not_le.mpr hn,show q.1.sum ≠ 0 by omega]

theorem window_bound (M : List ℕ) (hM : ∀ d ∈ M, 2 ≤ d) (b k : ℕ) :
    mass M (window b k) ≤ 1 + mass M (extra b k) := by
  induction M using (measure (@List.length ℕ)).wf.induction generalizing k with
  | h M ih =>
    change ∀ L : List ℕ, L.length < M.length → _ at ih
    rcases lt_trichotomy b k with h | rfl | h
    · exact (window_past M hM b k h).trans (le_add_of_nonneg_right (extra_nonneg _ _ _))
    · exact (window_eq M hM _).le
    by_cases hm : M.length = 0
    · rw [List.length_eq_zero_iff.mp hm,mass_zero,mass_zero]
      simp [window,extra,show ¬ b ≤ k by omega,show k ≠ b by omega]
    have hp : (0:ℚ) < M.length := by exact_mod_cast Nat.pos_of_ne_zero hm
    apply le_of_mul_le_mul_left _ hp
    rw [mass_step M (window b k) (by simp [window,show ¬ b ≤ k by omega])
      (by intro U U' V hp; simp only [window,hp.sum_eq]),mul_add,
      mass_step M (extra b k) (by simp [extra,show k ≠ b by omega])
      (by intro U U' V hp; simp only [extra,hp.sum_eq]),
      ← pick_const M 1,← pick_add]
    apply pick_le
    intro d L hp
    have hl := hp.length_eq
    rw [List.length_cons] at hl
    have hL := fun x (hx : x ∈ L) => hM x (hp.mem_iff.mp (List.mem_cons_of_mem _ hx))
    simpa only [window,extra,List.sum_cons,← Nat.add_assoc] using ih L (by omega) hL (k+d)

theorem mark_bound (M : List ℕ) (hM : ∀ d ∈ M, 2 ≤ d) (b : ℕ) (hb : 0 < b) :
    mass M (fun U V => (A U - 1) * window b 0 U V) ≤
      A M - 1 + mass M (extra b 0) := by
  by_cases hm : M.length = 0
  · rw [List.length_eq_zero_iff.mp hm,mass_zero,mass_zero]
    simp [window,extra,A,show (0:ℕ) ≠ b by omega]
  have hp : (0:ℚ) < M.length := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hs (U : List ℕ) : A U - 1 = (U.map recip).sum / U.length := by rw [A]; ring
  simp only [hs]
  apply le_of_mul_le_mul_left _ hp
  rw [mass_mark M (window b 0) (by intro U U' V hp; simp only [window,hp.sum_eq]) recip,
      mul_add,mul_div_cancel₀ _ hp.ne',
      mass_step M (extra b 0) (by simp [extra,show (0:ℕ) ≠ b by omega])
      (by intro U U' V hp; simp only [extra,hp.sum_eq]),
      ← pick_eq M (fun d _ => recip d) recip (by intros; rfl),← pick_add]
  apply pick_le
  intro d L h
  have hL := fun x (hx : x ∈ L) => hM x (h.mem_iff.mp (List.mem_cons_of_mem _ hx))
  have hd : (2 : ℚ) ≤ d := by exact_mod_cast hM d (h.mem_iff.mp List.mem_cons_self)
  have hden : 0 < (d : ℚ)-1 := by linarith
  have hr : 0 ≤ recip d := div_nonneg (by norm_num) hden.le
  have hu : recip d ≤ 1 := (div_le_iff₀ hden).mpr (by linarith)
  have h₁ := mul_le_mul_of_nonneg_left (window_bound L hL b d) hr
  rw [mul_add,mul_one] at h₁
  have h₂ := mul_le_mul_of_nonneg_right hu (extra_nonneg L b d)
  rw [one_mul] at h₂
  simpa only [window,extra,List.sum_cons,Nat.zero_add] using
    h₁.trans (add_le_add_left h₂ (recip d))


theorem reverse_extra (M : List ℕ) (hw : M.sum = 1169) :
    mass M (extra 591 0) = mass M (extra 576 0) := by
  have hl : (M.length : ℚ) ≠ 0 := by
    have hm : M.length ≠ 0 := by intro h; simp [List.length_eq_zero_iff.mp h] at hw
    exact_mod_cast hm
  have aux (b : ℕ) :
      (M.length : ℚ) * mass M (extra b 0) =
        pick M (fun d L => if d = 2 then mass L
          (fun U _ => if U.sum = b then 1 else 0) else 0) := by
    unfold extra
    simpa only [extra,Nat.zero_add,ite_mul,one_mul,zero_mul] using
      mass_last M (fun U _ => if U.sum = b then 1 else 0) (by intros; rfl) 2
  apply mul_left_cancel₀ hl
  rw [aux,aux]
  apply pick_congr
  intro d L hp
  split
  · next h =>
    subst d
    rw [mass_symm]
    apply mass_congr
    intro U V h
    have hh : U.sum + V.sum = L.sum := (List.sum_append.symm.trans (cuts_perm h).sum_eq)
    have hs := hp.sum_eq
    rw [List.sum_cons] at hs
    simp only [show V.sum = 591 ↔ U.sum = 576 by omega]
  · rfl

theorem suffix_bound (M : List ℕ) (hM : ∀ d ∈ M, 2 ≤ d) (hw : M.sum = 1169) :
    mass M (fun U V => (A V - 1) * window 576 0 U V) ≤
      A M - 1 + mass M (extra 576 0) := by
  rw [← reverse_extra M hw,mass_symm]
  refine le_trans (le_of_eq ?_) (mark_bound M hM 591 (by decide))
  apply mass_congr
  intro U V h
  have hh : U.sum + V.sum = M.sum := List.sum_append.symm.trans (cuts_perm h).sum_eq
  unfold window
  simp only [show (576 ≤ 0 + V.sum ∧ 0 + V.sum ≤ 576 + 2) ↔
           (591 ≤ 0 + U.sum ∧ 0 + U.sum ≤ 591 + 2) by omega]

end S590.One
