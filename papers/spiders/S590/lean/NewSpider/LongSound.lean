import NewSpider.Long
import NewSpider.FullSound
import NewSpider.ZeroSearch

/-! # The inexpensive lower bound on the number of hidden threes -/
namespace NewSpider.Scores
open G45 DP

theorem cheap_threes (σ : ℕ → ℕ) (M : List ℕ) (h : ∀ x ∈ M, σ x = 0 → x=3) :
    M.length - ex σ M ≤ M.count 3 := by
  induction M with
  | nil => simp [ex]
  | cons x M ih =>
    specialize ih (fun x hx => h _ (List.mem_cons_of_mem _ hx))
    have he := h x List.mem_cons_self
    simp only [List.length_cons,ex,List.map_cons,List.sum_cons,List.count_cons] at ih ⊢
    by_cases hh : x = 3
    · simp [hh] at *; omega
    · have ha : σ x ≠ 0 := fun h0 => hh (he h0)
      simp [hh]; omega

theorem enhanced_sound : ZeroSearch.Sound (enhanced choose) := by
  intro par jump xs d m Y hd hs hj hm dx hw hl hx h
  rw [enhanced] at h
  cases par with
  | true =>
    rw [if_pos rfl] at h
    exact testZero_sound true jump xs d m Y hd hs hj hm dx hw hl hx h
  | false =>
    rw [if_neg (by decide : ¬false = true),choose_eq] at h
    let p := params Nat.choose false xs d m jump
    have n : Node xs Y p := make_node (by omega) hs hm hw dx
    let extra := if d == 3 then bonus p.L (OneSearch.twos xs) (m-p.E) else 0
    have h' : test Nat.choose false jump xs d m (ZeroSearch.cap xs m + extra) = true := h
    have ht := test_sound (s := false) (by omega : 0 < d) hs hm hw dx h'
    have hy : ∀ x ∈ Y, d ≤ x := by
      intro x h'
      obtain ⟨u,rfl⟩ := dx _ h'
      omega
    have hc := ZeroSearch.cap_le xs Y hx (fun x h' => le_trans (by omega) (hy x h')) hw hl
    rw [hm] at hc
    have hS : (0:ℚ) < scale := by exact_mod_cast scale_pos
    apply Zero.nonneg_mark_bonus d (fixed xs) Y hd hx hy hw hl
    apply (mul_le_mul_iff_of_pos_left hS).mp
    rw [mul_add,mul_div_cancel₀ _ hS.ne',← mul_assoc,mul_comm (scale:ℚ) 2]
    rw [fee_zero,Nat.cast_add] at ht
    refine ht.trans (add_le_add hc (Nat.cast_le.mpr ?_))
    unfold extra
    split
    · next he =>
      rw [OneSearch.twos_eq,n.hl,List.length_append,← n.he,← hm]
      apply Zero.bonus_mono
      apply cheap_threes
      intro x hx hz
      obtain ⟨u,rfl⟩ := n.dx x hx
      rw [shift,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ n.hs] at hz
      rw [hz,mul_zero,add_zero]
      exact beq_iff_eq.mp he
    · exact Nat.zero_le _

theorem length_sound {test : ZeroSearch.Test} (hs : ZeroSearch.Sound test)
    (M : List ℕ) (hM : ∀ d ∈ M, 2 ≤ d) (hw : M.sum = 1170) (hl : 2 ≤ M.length)
    (hc : lengthCheck test M.length = true) : 0 ≤ balance M := by
  obtain ⟨Y,hp,hy⟩ := ZeroSearch.split_twos M hM
  rw [OneSearch.insert_eq,show fixed [] = [] by rfl,List.append_nil] at hp
  have hu := OneSearch.min_weight 3 Y hy
  have hj := hp.sum_eq
  have hk := hp.length_eq
  rw [List.sum_append,List.sum_replicate,nsmul_eq_mul,Nat.cast_id] at hj
  rw [List.length_append,List.length_replicate] at hk
  have hf : feasible M.length (M.count 2) = true := by
    simp only [feasible,Bool.and_eq_true, decide_eq_true_eq,Bool.or_eq_true,
      bne_iff_ne,beq_iff_eq]
    by_cases hem : Y = []
    · simp [hem] at hj hk; omega
    · have := List.length_pos_of_ne_nil hem; omega
  have hv := List.all_eq_true.mp hc (M.count 2) (List.mem_range.mpr (by omega))
  rw [hf] at hv
  exact ZeroSearch.byPair_sound hs M hM hw hl hv

end NewSpider.Scores
