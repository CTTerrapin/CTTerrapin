import Groups.Means

/-! # Singleton case. Positive terms and the probability budget.

A list M contains all the nonunit parts. Occurrences of a repeated part are
labelled by their positions. The cuts count all labelled subset choices.
-/
namespace S590.One
open G45 G45.Norm

/-- Probability of a prefix of weight 577 or 578. Such a prefix is
unique on each ordering of parts at least two. -/
def Q (M : List ℕ) : ℚ :=
  ((cuts M).map fun q => (if q.1.sum = 577 ∨ q.1.sum = 578 then (1:ℚ) else 0) /
    (M.length.choose q.1.length : ℚ)).sum

/-- Allowed probability, retaining the part of the cut at three from
selecting the singleton and one two. -/
def budget (M : List ℕ) : ℚ :=
  1 - ((M.map (fun d => if 4 ≤ d then recip d else 0)).sum / M.length) +
    ((M.count 2 : ℚ) / M.length) * (((M.map recip).sum - 1) / ((M.length:ℚ)-1))

def withoutTwo (M : List ℕ) : ℚ :=
  1 + ((M.map recip).sum - 1) / ((M.length:ℚ)-1)

theorem eq_three (U : List ℕ) (hu : ∀ d ∈ U, 2 ≤ d) (h : U.sum = 3) :
    U = [3] := by
  cases U with
  | nil => simp at h
  | cons d U =>
    have hd := hu d List.mem_cons_self
    rw [List.sum_cons] at h
    have hz := eq_nil U (fun _ h => hu _ (List.mem_cons_of_mem _ h)) (by omega)
    rw [hz] at h
    rw [hz, show d = 3 by simp at h; exact h]

theorem sum_pick_three (M : List ℕ) (hM : ∀ d ∈ M, 2 ≤ d) (c : ℚ) :
    ((cuts M).map fun q => if q.1.sum = 3 then c else 0).sum = (M.count 3 : ℚ) * c := by
  let g := fun (d : ℕ) => if d = 3 then c else 0
  have h : (M.map g).sum = (M.count 3 : ℚ) * c := by
    clear hM
    induction M with
    | nil => simp
    | cons d M ih =>
      rw [List.map_cons,List.sum_cons,ih,List.count_cons]
      by_cases hd : d = 3
      · simp [g,hd]; ring
      · simp [g,hd]
  rw [← h, ← pick_eq M (fun d _ => g d) g (fun _ _ _ => rfl), pick]
  apply sum_match
  intro q hq
  by_cases he : q.1.sum = 3
  · have hu := eq_three _ (cut_bound hM q hq).1 he
    simp [g,hu]
  · simp [g,he]

theorem mean_withoutTwo {M V : List ℕ} (hp : (2::V).Perm M) :
    A V = withoutTwo M := by
  rw [withoutTwo,← (hp.map recip).sum_eq,← hp.length_eq,List.map_cons,List.sum_cons,
    List.length_cons,show recip 2 = 1 by norm_num [recip],add_comm (1:ℚ) (V.map recip).sum,
    add_sub_cancel_right,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
  rfl

theorem three_fee (M : List ℕ) (hM : ∀ d ∈ M, 2 ≤ d) :
    ((cuts M).map (fee 1 3)).sum =
    (M.count 2 : ℚ) * (withoutTwo M / M.length) +
    (M.count 3 : ℚ) * ((3/2:ℚ) / M.length) := by
  rw [← sum_pick_two M hM, ← sum_pick_three M hM, ← List.sum_map_add]
  apply sum_match
  intro q hq
  have hp := perm_cut M q hq
  have hl := hp.length_eq
  rw [List.length_append] at hl
  simp only [fee,Nat.one_ne_zero,ite_false,hl]
  by_cases h : q.1.sum = 2
  · have hu := eq_two _ (cut_bound hM q hq).1 h
    rw [hu] at hp ⊢
    change (2::q.2).Perm M at hp
    rw [mean_withoutTwo hp]; simp
  by_cases ht : q.1.sum = 3
  · have hu := eq_three _ (cut_bound hM q hq).1 ht
    rw [hu]
    norm_num [A,recip]
  · have hn : 1 + q.1.sum ≠ 3 := by omega
    simp [h,ht,hn]

def gain (M : List ℕ) : ℚ :=
  1 + A M + 2*((M.count 2 : ℚ)/M.length) + 3/2*((M.count 3 : ℚ)/M.length)
  + ((M.count 2 : ℚ)/M.length) * withoutTwo M

theorem pos_terms (M : List ℕ) (hM : ∀ d ∈ M, 2 ≤ d) (hl : 2 ≤ M.length) :
    pathD (1::M) + cut 1 (1::M) + cut 2 (1::M) + cut 3 (1::M) = H M * gain M := by
  have hp := pair_pos path0 path1 1 (by decide) M hM hl
  change pathD (1::M) + cut 1 (1::M) + cut 2 (1::M) = _ at hp
  have hc := cut_eq path0 path1 M hM 1 3 (by decide)
  change cut 3 (1::M) = _ at hc
  rw [hp,hc,three_fee M hM]
  simp only [gain,reward,Nat.one_ne_zero,ite_false,Spider6053.R1]
  ring

theorem recip_split (M : List ℕ) (hM : ∀ d ∈ M, 2 ≤ d) :
    (M.map recip).sum = (M.count 2 : ℚ) + (M.count 3 : ℚ)/2 +
    (M.map (fun d => if 4 ≤ d then recip d else 0)).sum := by
  induction M with
  | nil => simp
  | cons d M ih =>
    have hd := hM d List.mem_cons_self
    have hb : d = 2 ∨ d = 3 ∨ 4 ≤ d := by omega
    rw [List.map_cons,List.sum_cons,ih (fun _ h => hM _ (List.mem_cons_of_mem _ h)),
        List.count_cons,List.count_cons,List.map_cons,List.sum_cons]
    rcases hb with rfl | rfl | h
    · norm_num [recip]; ring
    · norm_num [recip]; ring
    · simp [h,show d ≠ 2 by omega,show d ≠ 3 by omega]; ring

theorem gain_eq (M : List ℕ) (hM : ∀ d ∈ M, 2 ≤ d) :
    gain M = 1 + (M.count 2 : ℚ)/M.length + (M.count 3 : ℚ)/M.length
      + budget M + 2 * (A M - 1) + (M.count 2 : ℚ)/M.length := by
  rw [gain,withoutTwo,budget,A,recip_split M hM]
  ring

end S590.One
