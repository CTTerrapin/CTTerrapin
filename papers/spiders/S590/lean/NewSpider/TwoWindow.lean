import NewSpider.TwoCuts

/-!
# A short-window bound by first-label deletion

For a window [b,b+w] with w ≤ 3 and part sizes at least two, the
expected number of prefix hits is maximal for b = 0. The zero window
contains the empty prefix and only a possible first part of size ≤ w.
Deleting the first part and translating any positive starting point to
the left preserves this bound in expectation.
-/
namespace NewSpider
open G45

theorem mass_empty (M : List ℕ) (c : ℚ) :
    mass M (fun U _ => if U.length = 0 then c else 0) = c := by
  refine Eq.trans ?_ (cut_empty M (fun _ => c))
  apply congrArg List.sum
  apply List.map_congr_left
  intro q _
  by_cases h : q.1.length = 0 <;> simp [h]

theorem mass_constant_zero (M : List ℕ) : mass M (fun _ _ => 0) = 0 := by
  simp [mass]

theorem mass_mark_le (M : List ℕ) (g : ℕ → ℚ) (hg : ∀ a, 0 ≤ g a) :
    pick M (fun _ L => (L.map g).sum / L.length) ≤
      (M.length:ℚ) * ((M.map g).sum / M.length) := by
  by_cases h : M.length ≤ 1
  · cases M with
    | nil => simp [pick,cuts]
    | cons a M =>
      have hM : M = [] := by simpa using h
      subst M
      simpa [pick,cuts] using hg a
  have hn : (1:ℚ) < M.length := by exact_mod_cast (show 1 < M.length by omega)
  have hn0 : (0:ℚ) < M.length := by linarith
  have hn1 : (0:ℚ) < (M.length : ℚ) - 1 := by linarith
  have hsum :
      pick M (fun _ L => (L.map g).sum / L.length) * ((M.length : ℚ) - 1) +
      (M.map g).sum = (M.length:ℚ) * (M.map g).sum := by
    rw [← pick_mul_right,← pick_eq M (fun d _ => g d) g (by intros; rfl)]
    conv => rhs; rw [pick_eq M _ g (by intros; rfl),← pick_const]
    rw [← pick_add]
    apply pick_congr
    intro d L hp
    have hl : (L.length : ℚ) = (M.length : ℚ) - 1 := by
      rw [← hp.length_eq,List.length_cons,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
    rw [hl,div_mul_cancel₀ _ hn1.ne',← (hp.map g).sum_eq,List.map_cons,List.sum_cons, add_comm]
  rw [mul_div_cancel₀ _ hn0.ne']
  apply le_of_mul_le_mul_right _ hn1
  linarith

def hits (M : List ℕ) (b w : ℕ) : ℚ :=
  mass M (fun U _ => if b ≤ U.sum ∧ U.sum ≤ b+w then 1 else 0)

def small (w a : ℕ) : ℚ := if a ≤ w then 1 else 0

private theorem first_small (M : List ℕ) (hM : ∀ a ∈ M, 2 ≤ a)
    (w : ℕ) (hw : w ≤ 3) :
    mass M (fun U _ => if 0 < U.sum ∧ U.sum ≤ w then 1 else 0) =
      (M.map (small w)).sum / M.length := by
  by_cases hn : M = []
  · subst M
    simp [mass_zero]
  have hn' : (M.length:ℚ) ≠ 0 := by exact_mod_cast (List.length_pos_of_ne_nil hn).ne'
  apply mul_left_cancel₀ hn'
  rw [mass_step M _ (by simp) (by intro U U' V hp; rw [hp.sum_eq]),
    mul_div_cancel₀ _ hn']
  apply pick_eq
  intro d L hp
  have hd := hM d (hp.mem_iff.mp List.mem_cons_self)
  refine Eq.trans ?_ (mass_empty L (small w d))
  apply mass_congr
  intro U V hUV
  have hs : (U ++ V).Perm L := cuts_perm hUV
  rw [List.sum_cons]
  unfold small
  cases U with
  | nil =>
    simp only [List.sum_nil,Nat.add_zero,List.length_nil,if_true]
    split_ifs <;> first | rfl | omega
  | cons u U =>
    have hu := hM u (hp.mem_iff.mp (List.mem_cons_of_mem _
      (hs.mem_iff.mp (List.mem_append.mpr (.inl List.mem_cons_self)))))
    rw [List.sum_cons,List.length_cons,if_neg (by omega),if_neg (by omega)]

theorem hits_origin (M : List ℕ) (hM : ∀ a ∈ M, 2 ≤ a) (w : ℕ) (hw : w ≤ 3) :
    hits M 0 w = 1 + (M.map (small w)).sum / M.length := by
  rw [← first_small M hM w hw]
  refine Eq.trans ?_ (congrArg (· + _) (mass_empty M 1))
  dsimp only
  rw [← mass_add]
  apply mass_congr
  intro U V hUV
  have hp : (U ++ V).Perm M := cuts_perm hUV
  cases U with
  | nil => simp
  | cons d U =>
    have hd := hM d (hp.mem_iff.mp (List.mem_append.mpr (.inl List.mem_cons_self)))
    simp only [List.length_cons,List.sum_cons,Nat.succ_ne_zero,ite_false]
    split_ifs <;> first | omega | norm_num

theorem hits_le (M : List ℕ) (hM : ∀ a ∈ M, 2 ≤ a) (b w : ℕ) (hw : w ≤ 3) :
    hits M b w ≤ 1 + (M.map (small w)).sum / M.length := by
  induction M using (measure (@List.length ℕ)).wf.induction generalizing b with
  | h M ih =>
    change ∀ L : List ℕ, L.length < M.length → _ at ih
    by_cases hb : b = 0
    · subst b
      exact (hits_origin M hM w hw).le
    by_cases hn : M = []
    · subst M
      simp [hits,mass_zero,Nat.pos_of_ne_zero hb]
      split_ifs <;> first | omega | norm_num
    have hn' : (0:ℚ) < M.length := by exact_mod_cast List.length_pos_of_ne_nil hn
    apply le_of_mul_le_mul_left _ hn'
    unfold hits
    rw [mass_step M _ (by simp; omega) (by intro U U' V hp; rw [hp.sum_eq]),mul_add]
    refine le_trans ?_ (add_le_add (pick_const M 1).le
      (mass_mark_le M (small w) (by intro a; unfold small; split <;> norm_num)))
    rw [← pick_add]
    apply pick_le
    intro d L hp
    have hl := hp.length_eq
    rw [List.length_cons] at hl
    have hs : ∀ a ∈ L, 2 ≤ a :=
      fun a ha => hM a (hp.mem_iff.mp (List.mem_cons_of_mem _ ha))
    refine le_trans ?_ (ih L (by omega) hs (b-d))
    apply mass_le
    intro U V _
    rw [List.sum_cons]
    split_ifs <;> first | omega | norm_num

theorem mass_two (M : List ℕ) (hM : ∀ a ∈ M, 2 ≤ a) (b : ℕ) :
    mass M (fun U _ => if U.sum = b ∨ U.sum = b+1 then 1 else 0) ≤ 1 := by
  have hz : (M.map (small 1)).sum = 0 := by
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
    exact if_neg (by have := hM a ha; omega)
  have h := hits_le M hM b 1 (by decide)
  rw [hz,zero_div,add_zero] at h
  refine le_trans ?_ h
  apply mass_le
  intro U V _
  split_ifs <;> first | omega | norm_num

theorem mass_four (M : List ℕ) (hM : ∀ d ∈ M, 2 ≤ d) (b : ℕ) :
    mass M (fun U _ => if b ≤ U.sum ∧ U.sum ≤ b+3 then 1 else 0) ≤
      1 + (M.count 2 : ℚ) / M.length + (M.count 3 : ℚ) / M.length := by
  refine le_trans (hits_le M hM b 3 (by decide)) (le_of_eq ?_)
  rw [add_assoc,← add_div,← map_count,← map_count,← List.sum_map_add]
  apply congrArg (fun x : ℚ => 1 + x / M.length)
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  have := hM a ha
  unfold small
  split_ifs <;> first | omega | norm_num

theorem mass_next (M : List ℕ) (hM : ∀ d ∈ M, 2 ≤ d) (b d : ℕ) :
    mass M (fun U V => if U.sum = b ∨ U.sum = b+1 then (V.count d : ℚ) / V.length else 0) ≤
      (M.count d : ℚ) / M.length := by
  by_cases hn : M = []
  · subst M
    simp [mass_zero]
  have hn' : (0:ℚ) < M.length := by exact_mod_cast List.length_pos_of_ne_nil hn
  apply le_of_mul_le_mul_left _ hn'
  have hh := mass_last M (fun U _ => if U.sum = b ∨ U.sum = b+1 then 1 else 0)
    (by intros; rfl) d
  simp only [ite_mul,one_mul,zero_mul] at hh
  rw [hh,mul_div_cancel₀ _ hn'.ne',← pick_count]
  apply pick_le
  intro x L hp
  split
  · exact mass_two L (fun a ha => hM a (hp.mem_iff.mp (List.mem_cons_of_mem _ ha))) b
  · exact le_rfl

end NewSpider
