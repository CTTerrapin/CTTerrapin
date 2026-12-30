import Groups.Average
import NewSpiderExec.Group

/-! Proved conversion of a labelled binary choice tree to a list of compressed
selections. A run of t labels has choose(t,j) ways to choose j of them, even
when a different run happens to use the same label size. Intermediate pruning
requires only that omitted weights have nonpositive contribution. -/
namespace NewSpider.Scores
open G45
open Finset
namespace Compression

private def extend (d t : ℕ) (f : List ℕ → List ℕ → ℚ) (U V : List ℕ) : ℚ :=
  ∑ i ∈ range (t+1), (t.choose i : ℚ) *
    f (List.replicate i d ++ U) (List.replicate (t-i) d ++ V)

private theorem pascal (t : ℕ) (F : ℕ → ℚ) :
    (∑ i ∈ range (t+1+1), ((t+1).choose i : ℚ) * F i) =
    (∑ i ∈ range (t+1), (t.choose i : ℚ) * (F (i+1) + F i)) := by
  have h := sum_range_succ' (fun i => (t.choose i : ℚ) * F i) (t+1)
  rw [sum_range_succ, Nat.choose_eq_zero_of_lt (by omega : t<t+1), Nat.cast_zero, zero_mul,
    add_zero] at h
  rw [sum_range_succ']
  simp only [Nat.choose_succ_succ,Nat.cast_add,add_mul,mul_add,sum_add_distrib, Nat.choose_zero_right,
    Nat.cast_one,one_mul] at h ⊢
  rw [add_assoc, h]

private theorem extend_succ (d t : ℕ) (f : List ℕ → List ℕ → ℚ) (U V : List ℕ) :
    extend d (t+1) f U V = extend d t (fun a b => f (d::a) b + f a (d::b)) U V := by
  rw [extend,extend,pascal]
  apply sum_congr rfl
  intro i hi
  have h : t+1-i = (t-i)+1 := by have := mem_range.mp hi; omega
  simp only [Nat.add_sub_add_right,h,List.replicate_succ,List.cons_append]

private theorem choose_run (d t : ℕ) (f : List ℕ → List ℕ → ℚ) (X : List ℕ) :
    ((cuts (List.replicate t d ++ X)).map fun p => f p.1 p.2).sum =
    ((cuts X).map fun p => extend d t f p.1 p.2).sum := by
  induction t generalizing f with
  | zero => simp [extend]
  | succ t ih =>
    rw [List.replicate_succ, List.cons_append, cuts,List.map_append,List.sum_append,
      List.map_map,List.map_map]
    simp only [Function.comp_def, ← List.sum_map_add,extend_succ]
    exact ih (fun a b => f (d::a) b + f a (d::b))

private theorem extend_mem {X U V : List ℕ} (hm : (U,V) ∈ cuts X)
    (d t i : ℕ) (hi : i ≤ t) :
    (List.replicate i d ++ U, List.replicate (t-i) d ++ V) ∈ cuts (List.replicate t d ++ X) := by
  induction t generalizing i with
  | zero =>
    have hi' : i=0 := by omega
    simpa [hi'] using hm
  | succ t ih =>
    rw [List.replicate_succ, List.cons_append, cuts]
    cases i with
    | zero =>
      exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,ih 0 (by omega),
        by simp [List.replicate_succ]⟩))
    | succ i =>
      exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_,ih i (by omega),
        by simp [List.replicate_succ]⟩))

private theorem sum_more (C : Comb) (B d t : ℕ) (p : List Pick) (charge : Pick → ℚ) :
    ((p.flatMap (more C B d t)).map charge).sum =
    (p.map fun q => ((more C B d t q).map charge).sum).sum := by
  induction p with
  | nil => simp
  | cons q p ih => rw [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons]

private theorem range_sum (n : ℕ) (f : ℕ → ℚ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, List.sum_append, Finset.sum_range_succ,ih]

private theorem trim {n m : ℕ} (h : m ≤ n) (g : ℕ → ℚ)
    (hn : ∀ j ∈ range n, j ∉ range m → g j ≤ 0) :
    (∑ j ∈ range n, g j) ≤ ∑ j ∈ range m, g j := by
  have hh := sum_le_sum_of_subset_of_nonneg (f := fun j => -g j) (range_mono h)
    (fun i hi hg => neg_nonneg.mpr (hn i hi hg))
  simpa only [sum_neg_distrib,neg_le_neg_iff] using hh

private theorem apply_charge (B d t : ℕ) (U V X : List ℕ) (f : List ℕ → List ℕ → ℚ)
    (charge : Pick → ℚ) (hm : (U,V) ∈ cuts X) (hu : U.sum ≤ B) (k : ℕ)
    (hz : ∀ U V, (U,V) ∈ cuts (List.replicate t d ++ X) → B < U.sum → f U V ≤ 0)
    (hc : ∀ U V, (U,V) ∈ cuts (List.replicate t d ++ X) → U.sum ≤ B →
      ∀ k : ℕ, (k : ℚ) * f U V ≤ charge ⟨U.length,U.sum,(U.map high).sum,k⟩) :
    (k : ℚ) * extend d t f U V ≤
    ((more Nat.choose B d t ⟨U.length,U.sum,(U.map high).sum,k⟩).map charge).sum := by
  let top := if d=0 then t else min t ((B-U.sum)/d)
  have criterion (i : ℕ) (hi : i ≤ t) : i ≤ top ↔ (List.replicate i d ++ U).sum ≤ B := by
    simp only [List.sum_append,List.sum_replicate,nsmul_eq_mul,Nat.cast_id]
    by_cases h : d = 0
    · simp [top,h,hi,hu]
    · rw [show top = min t ((B-U.sum)/d) from if_neg h,le_min_iff, Nat.le_div_iff_mul_le (by omega)]
      omega
  have htop : top ≤ t := by unfold top; split <;> omega
  rw [extend,mul_sum,more,List.map_map,range_sum]
  apply le_trans (trim (Nat.succ_le_succ htop) _ ?_)
  · apply sum_le_sum
    intro j hj
    have hj' : j ≤ top := Nat.le_of_lt_succ (mem_range.mp hj)
    have hjt := hj'.trans htop
    have hh := hc _ _ (extend_mem hm d t j hjt) ((criterion j hjt).mp hj') (t.choose j * k)
    simpa only [Nat.cast_mul,List.length_append,List.length_replicate,List.sum_append,
      List.sum_replicate,List.map_append,List.map_replicate,nsmul_eq_mul,Nat.cast_id,Pick.add,Function.comp_apply,
      ← mul_assoc,mul_comm (k:ℚ) (t.choose j:ℚ)] using hh
  · intro j hj hn
    have hjt := Nat.le_of_lt_succ (mem_range.mp hj)
    have hneg : ¬j ≤ top := by simpa only [mem_range,Nat.lt_succ_iff] using hn
    have hh := hz _ _ (extend_mem hm d t j hjt) (lt_of_not_ge (mt (criterion j hjt).mpr hneg))
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (mul_nonpos_of_nonneg_of_nonpos
      (by positivity) hh)

end Compression

open Compression in
theorem group_bound (B : ℕ) (xs : Blocks) (f : List ℕ → List ℕ → ℚ) (charge : Pick → ℚ)
    (hf : ∀ (a b c d : List ℕ), a.Perm b → c.Perm d → f a c = f b d)
    (hz : ∀ U V, (U,V) ∈ cuts (fixed xs) → B < U.sum → f U V ≤ 0)
    (hc : ∀ U V, (U,V) ∈ cuts (fixed xs) → U.sum ≤ B → ∀ k : ℕ,
      (k : ℚ) * f U V ≤ charge ⟨U.length,U.sum,(U.map high).sum,k⟩) :
    ((cuts (fixed xs)).map (fun p => f p.1 p.2)).sum ≤ ((picks Nat.choose B xs).map charge).sum := by
  induction xs generalizing f charge with
  | nil =>
    have h := hc [] [] (by simp [fixed,cuts]) (by simp) 1
    simpa [cuts,fixed,picks] using h
  | cons q xs ih =>
    rcases q with ⟨d,t⟩
    have he : fixed ((d,t)::xs) = List.replicate t d ++ fixed xs := rfl
    rw [he] at hz hc ⊢
    rw [choose_run,picks,sum_more]
    apply ih
    · intro a b c e hl hr
      unfold extend
      apply sum_congr rfl
      intro j _
      rw [hf _ _ _ _ (hl.append_left _) (hr.append_left _)]
    · intro U V hm hg
      unfold extend
      apply sum_nonpos
      intro j hj
      apply mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
      apply hz _ _ (extend_mem hm d t j (Nat.le_of_lt_succ (mem_range.mp hj)))
      rw [List.sum_append]
      omega
    · intro U V hm hu k
      exact apply_charge B d t U V _ _ _ hm hu k hz hc

end NewSpider.Scores
