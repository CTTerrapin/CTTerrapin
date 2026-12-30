import Groups.PathBase
import Groups.Label

/-! Path coefficients with zero or one singleton. A labelled coefficient
counts a selection of each copy of a repeated part separately. -/
namespace G45

private def core (M : List ℕ) : ℚ :=
  (M.length-1).factorial * (M.map (fun (d : ℕ) => (d:ℚ)-1)).prod

private theorem full_eq (M : List ℕ) (h : 0 < M.length) :
    H M = (M.length:ℚ) * core M := by
  cases M with
  | nil => contradiction
  | cons a M => simp [H,core,Nat.factorial_succ,mul_assoc]

private theorem core_eq (M : List ℕ) (d : ℕ) (q : List ℕ) (h : (d::q).Perm M) :
    ((d:ℚ)-1) * H q = core M := by
  unfold H core
  rw [← h.length_eq,← (h.map (fun (i : ℕ) => (i:ℚ)-1)).prod_eq,
    List.length_cons,Nat.add_sub_cancel,List.map_cons,List.prod_cons]
  ring

private theorem affine_sum (M : List ℕ) (c a b : ℚ) :
    (M.map (fun d => c * (1 + (a-recip d)/b))).sum =
    c * (M.length + ((M.length:ℚ)*a - (M.map recip).sum)/b) := by
  induction M with
  | nil => simp
  | cons d q ih =>
    rw [List.map_cons,List.sum_cons,ih,List.length_cons,List.map_cons,List.sum_cons]
    push_cast
    ring

def Step (P : List ℕ → ℚ) : Prop :=
  ∀ M : List ℕ, 0 ∉ M → P M = (if M.length ≤ 1 then 1 else 0) +
    ((cuts M).map fun q => if q.1.length = 1 then ((q.1.sum:ℚ)-1) * P q.2 else 0).sum

private theorem step_pick (P : List ℕ → ℚ) (hstep : Step P)
    (M : List ℕ) (h : 0 ∉ M) :
    P M = (if M.length ≤ 1 then 1 else 0) +
      pick M (fun d q => ((d:ℚ)-1)*P q) := hstep M h

theorem path0_step (P : List ℕ → ℚ) (hstep : Step P)
    (M : List ℕ) (hs : ∀ d ∈ M, 2 ≤ d) : P M = H M * A M := by
  induction M using (measure (@List.length ℕ)).wf.induction with
  | h M ih =>
    change ∀ q : List ℕ, q.length < M.length → _ at ih
    have h0 : 0 ∉ M := fun h => by have := hs 0 h; omega
    rw [step_pick P hstep M h0]
    by_cases hL : M.length ≤ 1
    · cases M with
      | nil => simp [pick,H,A,cuts]
      | cons d q =>
        have hq : q = [] := by simpa using hL
        subst q
        have hd : (0:ℚ) < (d:ℚ)-1 := sub_pos.mpr (by exact_mod_cast hs d List.mem_cons_self)
        have he : P [] = 1 := by simpa [cuts] using hstep [] (by simp)
        simp [pick,cuts,H,A,recip,he]
        field_simp
    · rw [if_neg hL,zero_add]
      let g := fun d => core M * (1 + ((M.map recip).sum-recip d)/((M.length:ℚ)-1))
      have aux (d : ℕ) (q : List ℕ) (h : (d::q).Perm M) :
          ((d:ℚ)-1) * P q = g d := by
        have hlen := h.length_eq
        rw [List.length_cons] at hlen
        have hsq : ∀ i ∈ q, 2 ≤ i := by
          intro i hi
          exact hs i (h.mem_iff.mp (List.mem_cons_of_mem _ hi))
        have hl : (q.length:ℚ) = M.length-1 := by
          rw [← hlen,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
        have hr : (q.map recip).sum = (M.map recip).sum - recip d := by
          rw [← (h.map recip).sum_eq, List.map_cons, List.sum_cons]
          ring
        rw [ih q (by omega) hsq, ← mul_assoc, core_eq M d q h, A, hl, hr]
      rw [pick_eq M _ g aux]
      unfold g
      rw [affine_sum,full_eq M (by omega), A]
      have hm : (1 : ℚ) < M.length := by exact_mod_cast (show 1 < M.length by omega)
      have hm' : (0:ℚ) < M.length := by linarith
      have hd : (0:ℚ) < (M.length:ℚ)-1 := by linarith
      field_simp
      ring

theorem path1_step (P : List ℕ → ℚ) (hstep : Step P)
    (M : List ℕ) (hs : ∀ d ∈ M, 2 ≤ d) : P (1::M) = H M := by
  induction M using (measure (@List.length ℕ)).wf.induction with
  | h M ih =>
    change ∀ q : List ℕ, q.length < M.length → _ at ih
    have h0 : 0 ∉ M := fun h => by have := hs 0 h; omega
    rw [step_pick P hstep _ (by simp [h0]),pick_cons]
    simp only [Nat.cast_one,sub_self,zero_mul,zero_add]
    by_cases hL : M.length = 0
    · rw [List.length_eq_zero_iff.mp hL]
      simp [H,pick,cuts]
    · have aux (d : ℕ) (q : List ℕ) (h : (d::q).Perm M) :
          ((d:ℚ)-1) * P (1::q) = core M := by
        have hlen := h.length_eq
        rw [List.length_cons] at hlen
        rw [ih q (by omega) (fun i hi => hs i (h.mem_iff.mp (List.mem_cons_of_mem _ hi)))]
        exact core_eq M d q h
      rw [pick_eq M _ (fun _ => core M) aux,List.map_const',List.sum_replicate,
        nsmul_eq_mul,full_eq M (by omega),if_neg (by rw [List.length_cons]; omega),zero_add]

theorem path0 (M : List ℕ) (hs : ∀ d ∈ M, 2 ≤ d) : pathD M = H M * A M :=
  path0_step pathD pathD_step M hs

theorem path1 (M : List ℕ) (hs : ∀ d ∈ M, 2 ≤ d) : pathD (1::M) = H M :=
  path1_step pathD pathD_step M hs

end G45
