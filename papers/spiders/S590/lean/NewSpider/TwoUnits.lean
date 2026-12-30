import NewSpider.TwoWindow
import Groups.Means

/-!
# At least two singletons

The labelled path coefficient vanishes whenever two parts are 1. With
exactly two such parts in a product, each path must receive exactly one.
Either assignment contributes the same cut mass. A window starting at
zero dominates all others by the short-window theorem.
-/
namespace NewSpider
open G45

theorem path_two_zero (N : List ℕ) (hN : 0 ∉ N) : pathD (1::1::N) = 0 := by
  induction N using (measure (@List.length ℕ)).wf.induction with
  | h N ih =>
    change ∀ L : List ℕ, L.length < N.length → _ at ih
    have h : Step pathD := pathD_step
    have hh : pathD (1::1::N) = (if (1::1::N).length ≤ 1 then 1 else 0) +
        pick (1::1::N) (fun d L => ((d:ℚ)-1)*pathD L) :=
      h _ (by simp [hN])
    rw [hh,if_neg (by simp),pick_cons,pick_cons]
    simp only [Nat.cast_one,sub_self,zero_mul,zero_add]
    refine Eq.trans ?_ (pick_const N 0 |>.trans (mul_zero _))
    apply pick_congr
    intro d L hp
    have hl := hp.length_eq
    rw [List.length_cons] at hl
    have hz : 0 ∉ L := fun h => hN (hp.mem_iff.mp (List.mem_cons_of_mem _ h))
    rw [ih L (by omega) hz,mul_zero]

theorem cut_three_zero (s : ℕ) (N : List ℕ) (hN : 0 ∉ N) :
    cut s (1::1::1::N) = 0 := by
  simp only [cut,cuts,List.map_append,List.sum_append,List.map_map,
    Function.comp_def,← List.sum_map_add]
  apply List.sum_eq_zero
  intro z hz
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hz
  obtain ⟨hu,hv⟩ := (split_info q hq).2 hN
  simp [path_two_zero _ hu,path_two_zero _ hv,path_two_zero (1::q.1) (by simp [hu]),
    path_two_zero (1::q.2) (by simp [hv])]

theorem cut_pair_ones (s : ℕ) (M : List ℕ) (hM : ∀ d ∈ M, 2 ≤ d) :
    cut (s+1) (1::1::M) = (2 * H M) *
      mass M (fun U _ => if U.sum = s then 1 else 0) := by
  simp only [cut,cuts,List.map_append,List.sum_append,List.map_map,
    Function.comp_def,← List.sum_map_add,mass,← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro q hq
  obtain ⟨hu,hv⟩ := Norm.cut_bound hM q hq
  have hz : 0 ∉ M := fun h => by have := hM 0 h; omega
  obtain ⟨hu0,hv0⟩ := (split_info q hq).2 hz
  have hl := (cuts_perm hq).length_eq
  rw [List.length_append] at hl
  have hp := Norm.h_product (cuts_perm hq)
  rw [hl] at hp
  simp only [path_two_zero _ hu0,path_two_zero _ hv0,path1 _ hu,path1 _ hv,
    hp,List.sum_cons,zero_mul,mul_zero,ite_self,zero_add,add_zero]
  split_ifs <;> first | omega | ring1

theorem pair_ones_window (b : ℕ) (M : List ℕ) (hM : ∀ d ∈ M, 2 ≤ d) :
    cut (b+1) (1::1::M) + cut (b+2) (1::1::M) + cut (b+3) (1::1::M) =
      2 * H M * hits M b 2 := by
  rw [cut_pair_ones b M hM,cut_pair_ones (b+1) M hM,cut_pair_ones (b+2) M hM,
    ← mul_add,← mul_add,← mass_add,← mass_add]
  apply congrArg ((2 * H M) * ·)
  apply mass_congr
  intro U V _
  split_ifs <;> first | omega | norm_num

theorem two_units (r : ℕ) (hr : 2 ≤ r) (M : List ℕ) (hM : ∀ d ∈ M, 2 ≤ d) (b : ℕ) :
    let p := List.replicate r 1 ++ M
    cut (b+1) p + cut (b+2) p + cut (b+3) p ≤ pathD p + cut 1 p + cut 2 p + cut 3 p := by
  have hz : 0 ∉ M := fun h => by have := hM 0 h; omega
  dsimp only
  by_cases hr2 : r = 2
  · subst r
    change cut (b+1) (1::1::M) + cut (b+2) (1::1::M) + cut (b+3) (1::1::M) ≤
      pathD (1::1::M) + cut 1 (1::1::M) + cut 2 (1::1::M) + cut 3 (1::1::M)
    rw [path_two_zero M hz,zero_add,pair_ones_window b M hM,pair_ones_window 0 M hM,
      hits_origin M hM 2 (by decide)]
    exact mul_le_mul_of_nonneg_left (hits_le M hM b 2 (by decide)) (by
      have := H_pos M hM
      positivity)
  · obtain ⟨k,hk⟩ : ∃ k : ℕ, r = k+1+1+1 := ⟨r-3,by omega⟩
    subst r
    have hz' : 0 ∉ List.replicate k 1 ++ M := by simp [hz]
    rw [List.replicate_succ,List.replicate_succ,List.replicate_succ]
    simp only [List.cons_append,cut_three_zero _ _ hz',
      path_two_zero (1 :: (List.replicate k 1 ++ M)) (by simp [hz']), zero_add, le_refl]

end NewSpider
