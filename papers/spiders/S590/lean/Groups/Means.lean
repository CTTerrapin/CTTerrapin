import Groups.Path
import Groups.LabelDefs
import Groups.PathBase
import Groups.Defs
/-!
# From signed labelled path derivatives to the normalized subset test

All cuts count labels, including labels of the same size. Their contribution is
normalized by the common positive weight H of the nonunit parts. Only the zero
and one singleton cases are needed by the search.
-/

namespace G45
namespace Norm
abbrev Split := List ℕ × List ℕ

theorem perm_cut (M : List ℕ) (q : Split) (h : q ∈ cuts M) :
    (q.1 ++ q.2).Perm M := by
  induction M generalizing q with
  | nil =>
    simp only [cuts, List.mem_singleton] at h
    subst q
    exact .refl _
  | cons a M ih =>
    rw [cuts] at h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
      exact (ih r hr).cons a
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
      exact List.perm_middle.trans ((ih r hr).cons a)

theorem cut_bound {M : List ℕ} (hM : ∀ d ∈ M, 2 ≤ d)
    (q : Split) (h : q ∈ cuts M) : (∀ d ∈ q.1, 2 ≤ d) ∧ (∀ d ∈ q.2, 2 ≤ d) := by
  have hp := perm_cut M q h
  exact ⟨fun d hd => hM d (hp.mem_iff.mp (List.mem_append.mpr (.inl hd))),
    fun d hd => hM d (hp.mem_iff.mp (List.mem_append.mpr (.inr hd)))⟩

theorem eq_nil (U : List ℕ) (hu : ∀ d ∈ U, 2 ≤ d) (h : U.sum < 2) :
    U = [] := by
  cases U with
  | nil => rfl
  | cons d U =>
    have hd := hu d List.mem_cons_self
    rw [List.sum_cons] at h
    omega

theorem eq_two (U : List ℕ) (hu : ∀ d ∈ U, 2 ≤ d) (h : U.sum = 2) :
    U = [2] := by
  cases U with
  | nil => simp at h
  | cons d U =>
    have hd := hu d List.mem_cons_self
    rw [List.sum_cons] at h
    have hz := eq_nil U (fun _ h => hu _ (List.mem_cons_of_mem _ h)) (by omega)
    rw [hz, show d = 2 by omega]

theorem h_product {M U V : List ℕ} (hp : (U ++ V).Perm M) :
    H U * H V = H M / ((U.length+V.length).choose U.length : ℚ) := by
  have hc : (0:ℚ) < (U.length+V.length).choose U.length :=
    by exact_mod_cast Nat.choose_pos (Nat.le_add_right _ _)
  have h := hp.length_eq
  rw [List.length_append] at h
  have hf : (((U.length + V.length).choose U.length : ℚ) *
      U.length.factorial * V.length.factorial) = M.length.factorial := by
    have h₁ := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right U.length V.length)
    rw [Nat.add_sub_cancel_left] at h₁
    rw [← h]
    exact_mod_cast h₁
  rw [eq_div_iff hc.ne', H, H, H, ← hf, ← (hp.map _).prod_eq, List.map_append, List.prod_append]
  ring

theorem mean_perm {U V : List ℕ} (hp : U.Perm V) : A U = A V := by
  rw [A,A,(hp.map _).sum_eq,hp.length_eq]

theorem mean_without_two {M V : List ℕ} (hL : 2 ≤ M.length)
    (hp : (2::V).Perm M) :
    A V = ((M.length : ℚ)*A M-2)/((M.length : ℚ)-1) := by
  have hv := hp.length_eq
  rw [List.length_cons] at hv
  have hv' : (0:ℚ) < V.length := by exact_mod_cast (show 0 < V.length by omega)
  have hp' : 0 < (V.length:ℚ)+1 := by positivity
  rw [← mean_perm hp, A, A, ← hv, List.length_cons, List.map_cons, List.sum_cons]
  norm_num [recip]
  field_simp
  ring

theorem sum_match {α : Type} (l : List α) (f g : α → ℚ)
    (h : ∀ a ∈ l, f a = g a) : (l.map f).sum = (l.map g).sum :=
  congrArg List.sum (List.map_congr_left h)

theorem sum_pick_zero (M : List ℕ) (hM : ∀ d ∈ M, 2 ≤ d) (c : ℚ) :
    ((cuts M).map fun q => if q.1.sum = 0 then c else 0).sum = c := by
  induction M with
  | nil => simp [cuts]
  | cons a M ih =>
    have ha := hM a List.mem_cons_self
    have h : ∀ q : Split, a + q.1.sum ≠ 0 := by intros; omega
    rw [cuts,List.map_append,List.sum_append,List.map_map,List.map_map]
    simp only [Function.comp_def,List.sum_cons,h,ite_false]
    simp [ih (fun d hd => hM d (List.mem_cons_of_mem _ hd))]

theorem sum_pick_two (M : List ℕ) (hM : ∀ d ∈ M, 2 ≤ d) (c : ℚ) :
    ((cuts M).map fun q => if q.1.sum = 2 then c else 0).sum = (M.count 2 : ℚ) * c := by
  induction M with
  | nil => simp [cuts]
  | cons a M ih =>
    have ha := hM a List.mem_cons_self
    have hM' := fun d (h : d ∈ M) => hM d (List.mem_cons_of_mem _ h)
    rw [cuts,List.map_append,List.sum_append,List.map_map,List.map_map]
    simp only [Function.comp_def,List.sum_cons]
    rw [ih hM', List.count_cons]
    by_cases he : a = 2
    · subst a
      simp only [Nat.add_eq_left, beq_self_eq_true, if_true]
      rw [sum_pick_zero M hM',Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    · have h : ∀ q : Split, a + q.1.sum ≠ 2 := by intros; omega
      simp [he,h]


def fee (r s : ℕ) (q : Split) : ℚ :=
  let den := (q.1.length+q.2.length).choose q.1.length
  if r=0 then
    if q.1.sum=s then A q.1 * A q.2 / den else 0
  else
    (if 1+q.1.sum=s then A q.2 / den else 0) +
    (if q.1.sum=s then A q.1 / den else 0)

section Labelled
variable (p0 : ∀ M : List ℕ, (∀ d ∈ M, 2 ≤ d) → pathD M = H M * A M)
    (p1 : ∀ M : List ℕ, (∀ d ∈ M, 2 ≤ d) → pathD (1::M) = H M)
include p0 p1

theorem cut_eq (M : List ℕ) (hM : ∀ d ∈ M, 2 ≤ d)
    (r s : ℕ) (hr : r ≤ 1) :
    cut s (List.replicate r 1 ++ M) = H M * ((cuts M).map (fee r s)).sum := by
  rw [← List.sum_map_mul_left]
  have rh : r = 0 ∨ r = 1 := by omega
  rcases rh with rfl | rfl
  · change cut s M = _
    rw [cut]
    apply sum_match
    intro q h
    obtain ⟨hu,hv⟩ := cut_bound hM q h
    have he := h_product (perm_cut M q h)
    simp only [fee,ite_true,p0 q.1 hu,p0 q.2 hv]
    split
    · rw [mul_mul_mul_comm,he]
      ring
    · simp
  · change cut s (1::M) = _
    rw [cut, cuts, List.map_append, List.sum_append, List.map_map, List.map_map, ← List.sum_map_add]
    apply sum_match
    intro q h
    obtain ⟨hu,hv⟩ := cut_bound hM q h
    have he := h_product (perm_cut M q h)
    simp only [Function.comp_def,List.sum_cons,p0 q.1 hu,p0 q.2 hv,p1 q.1 hu,p1 q.2 hv,
      fee,Nat.one_ne_zero,ite_false]
    rw [← mul_assoc,mul_right_comm (H q.1) (A q.1),he]
    split_ifs <;> ring

theorem pair_neg (b r : ℕ) (hr : r ≤ 1) (M : List ℕ) (hM : ∀ d ∈ M, 2 ≤ d) :
    cut (b+1) (List.replicate r 1 ++ M) + cut (b+2) (List.replicate r 1 ++ M) =
    H M * totalLoss b r M := by
  rw [cut_eq p0 p1 M hM _ _ hr, cut_eq p0 p1 M hM _ _ hr, ← mul_add, ← List.sum_map_add]
  apply congrArg (H M * ·)
  apply sum_match
  intro q _
  simp only [fee,loss]
  split_ifs <;> first | omega | ring1

end Labelled

theorem one_fee (M : List ℕ) (hM : ∀ d ∈ M, 2 ≤ d)
    (r : ℕ) :
    ((cuts M).map (fee r 1)).sum = if r = 0 then 0 else A M := by
  rw [← sum_pick_zero M hM (if r = 0 then 0 else A M)]
  apply sum_match
  intro q h
  have hn : q.1.sum ≠ 1 := by
    intro he
    have hz := eq_nil q.1 (cut_bound hM q h).1 (by omega)
    simp [hz] at he
  by_cases he : q.1.sum = 0
  · have hz := eq_nil q.1 (cut_bound hM q h).1 (by omega)
    have he' := perm_cut M q h
    rw [hz,List.nil_append] at he'
    simp [fee,hz,mean_perm he']
  · have h1 : 1+q.1.sum ≠ 1 := by omega
    simp [fee,h1,hn,he]

theorem two_fee (M : List ℕ) (hM : ∀ d ∈ M, 2 ≤ d) (hl : 2 ≤ M.length)
    (r : ℕ) :
    ((cuts M).map (fee r 2)).sum =
    (M.count 2 : ℚ) * (if r=0 then 2 * (((M.length:ℚ)*A M-2)/(M.length-1)) / M.length else 2 / M.length) := by
  rw [← sum_pick_two M hM]
  apply sum_match
  intro q h
  have hn : 1+q.1.sum ≠ 2 := by
    intro he
    have hz := eq_nil q.1 (cut_bound hM q h).1 (by omega)
    simp [hz] at he
  by_cases he : q.1.sum = 2
  · have hz := eq_two q.1 (cut_bound hM q h).1 he
    have he' := perm_cut M q h
    rw [hz,show [2] ++ q.2 = 2::q.2 by rfl] at he'
    have hlen := he'.length_eq
    rw [List.length_cons,Nat.add_comm] at hlen
    have ha : A [2] = 2 := by norm_num [A,recip]
    simp only [fee, if_neg hn, if_pos he, hz, List.length_cons,List.length_nil, ha,
      mean_without_two hl he',hlen,Nat.choose_one_right,zero_add]
    norm_num
  · simp [fee,hn,he]

section Labelled
variable (p0 : ∀ M : List ℕ, (∀ d ∈ M, 2 ≤ d) → pathD M = H M * A M)
    (p1 : ∀ M : List ℕ, (∀ d ∈ M, 2 ≤ d) → pathD (1::M) = H M)
include p0 p1
theorem pair_pos (r : ℕ) (hr : r ≤ 1) (M : List ℕ) (hM : ∀ d ∈ M, 2 ≤ d)
    (hl : 2 ≤ M.length) :
    pathD (List.replicate r 1 ++ M) + cut 1 (List.replicate r 1 ++ M)
      + cut 2 (List.replicate r 1 ++ M) = H M * reward r M := by
  rw [cut_eq p0 p1 M hM _ _ hr, cut_eq p0 p1 M hM _ _ hr, one_fee M hM _,two_fee M hM hl]
  have h : r = 0 ∨ r = 1 := by omega
  rcases h with rfl | rfl
  · change pathD M + _ + _ = _
    rw [p0 M hM]
    simp only [reward,if_true,Spider6053.R0]
    ring
  · change pathD (1::M) + _ + _ = _
    rw [p1 M hM]
    simp only [reward,Nat.one_ne_zero,if_false,Spider6053.R1]
    ring

theorem score_of_labelled {b r : ℕ} {M : List ℕ} (hr : r ≤ 1)
    (hM : ∀ d ∈ M, 2 ≤ d) (hl : 2 ≤ M.length)
    (hc : let m := List.replicate r 1 ++ M
          pathD m + cut 1 m + cut 2 m - cut (b+1) m - cut (b+2) m < 0) :
    reward r M < totalLoss b r M := by
  dsimp only at hc
  rw [sub_sub,sub_neg,pair_pos p0 p1 r hr M hM hl,pair_neg p0 p1 b r hr M hM] at hc
  exact lt_of_mul_lt_mul_left hc (H_pos M hM).le
end Labelled

end Norm

/-- Every actual negative coefficient has loss strictly greater than reward.
No assumption about search coverage or rounding is made here. -/
theorem score_negative {b r n : ℕ} {p M : List ℕ} (hb : 2 ≤ b) (hr : r ≤ 1)
    (hM : ∀ d ∈ M, 2 ≤ d) (hl : 2 ≤ M.length) (hbig : b+2 < M.sum) (h : M.sum+r=n)
    (hp : p.Perm (List.replicate r 1 ++ M)) (hn : Spider.coef (Spider6053.formal b n) p < 0) :
    reward r M < totalLoss b r M := by
  apply Norm.score_of_labelled path0 path1 hr hM hl
  have hs : (List.replicate r 1 ++ M).sum = n := by
    rw [List.sum_append,List.sum_replicate,smul_eq_mul,mul_one]
    omega
  have hz : 0 ∉ List.replicate r 1 ++ M := by
    have hh : 0 ∉ M := fun h => by have := hM _ h; omega
    simp [hh]
  exact labelled_negative hb (by omega) hs hz hp hn
end G45
