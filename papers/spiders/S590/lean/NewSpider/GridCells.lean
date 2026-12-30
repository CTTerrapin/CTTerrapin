import NewSpider.GridValue

/-! # Each grid cell is paid once at its actual level -/
namespace NewSpider.Grid
open DP Full

theorem eval_const {α : Type} [Inhabited α] (a : Array α) (f : α → ℕ) :
    eval a (fun _ x => (f x : ℚ)) = ((a.map f).sum : ℚ) := by
  obtain ⟨L⟩ := a
  induction L using List.reverseRecOn with
  | nil => simp [eval,← Array.sum_eq_sum_toList]
  | append_singleton L x ih =>
    let a : Array α := ⟨L⟩
    have he : (⟨L ++ [x]⟩ : Array α) = a.push x := by
      apply Array.toList_inj.mp
      rw [Array.push_toList]
    rw [he]
    unfold eval
    rw [Array.size_push,Finset.sum_range_succ,Array.getElem?_push_size,Array.map_push,
        ← Array.sum_eq_sum_toList,Array.push_toList,List.sum_append,
        List.sum_singleton,Nat.cast_add,Array.sum_eq_sum_toList]
    change _ + (f x : ℚ) = _
    congr 1
    refine Eq.trans ?_ ih
    apply Finset.sum_congr rfl
    intro j hj
    rw [Array.getElem?_push_lt (Finset.mem_range.mp hj),← Array.getElem?_eq_getElem (Finset.mem_range.mp hj)]

theorem value_total (a : Table) (u : ℕ → ℕ) : value a u ≤ (total a : ℚ) := by
  rw [total,← eval_const]
  unfold value eval
  apply Finset.sum_le_sum
  intro t _
  let r := col a t
  have hr := eval_const r (fun x => x)
  simp only [Array.map_id'] at hr
  change ∑ j ∈ Finset.range r.size, credit u t j (get r j) ≤ (r.sum:ℚ)
  rw [← hr]
  unfold eval
  apply Finset.sum_le_sum
  intro j _
  unfold credit
  split
  · exact le_rfl
  · exact Nat.cast_nonneg _

theorem mem_sparse (a : Row) (k : ℕ) (h : get a k ≠ 0) :
    (k,get a k) ∈ sparse a := by
  have hk : k < a.size := by
    by_contra! hx
    simp [DP.get,Array.getElem?_eq_none hx] at h
  let step := fun xs (j : ℕ) => if get a j = 0 then xs else (j,get a j)::xs
  suffices ∀ (js : List ℕ) (xs : List (ℕ × ℕ)), k ∈ js ∨ (k,get a k) ∈ xs →
      (k,get a k) ∈ js.foldl step xs from this _ _ (.inl (List.mem_range.mpr hk))
  intro js
  induction js with
  | nil => intro xs; simp
  | cons j js ih =>
    intro xs hm
    rw [List.foldl_cons]
    apply ih
    rcases hm with hm|hm
    · rcases List.mem_cons.mp hm with rfl|hm
      · simp [step,h]
      · exact .inl hm
    · unfold step
      split <;> simp [hm]

theorem fetch_prepare (R : Reward) (m h : ℕ) (hh : h ≤ m) :
    fetch (prepare R m) h = sparse (R h) := by
  simp [fetch,prepare,Array.getElem?_ofFn,show h < m+1 by omega]

def ValidCell (p : Info) (u : ℕ → ℕ) (i j : ℕ) : Prop :=
  Monotone u ∧ j ≤ p.e ∧ u j ≤ p.B ∧
    (i+j = 0 → i+2*u j = 0) ∧ (i+j = p.m → i+2*u j = p.E)

def rate (num den v : ℕ) : ℚ := (num:ℚ) * v / den

theorem applyEntry_gain {p : Info} (u : ℕ → ℕ) (i j num den : ℕ)
    (hv : ValidCell p u i j) (hd : 0 < den)
    (a : Table) (ha : Sized a p.B p.e) (kv : ℕ × ℕ) :
    Sized (applyEntry p i j num den a kv) p.B p.e ∧
    value a u + (if kv.1 = i+2*u j then rate num den kv.2 else 0) ≤
      value (applyEntry p i j num den a kv) u := by
  obtain ⟨hu,hj,hb,h0,hE⟩ := hv
  unfold applyEntry
  dsimp only
  split
  · next h =>
    have he : kv.1 ≠ i+2*u j := by
      simp only [Bool.or_eq_true,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,decide_eq_true_eq] at h
      omega
    simp [ha,he]
  · next h =>
    refine ⟨sized_update ha _ _ _ _,?_⟩
    have ht : (kv.1-i)/2 ≤ p.B := by
      simp only [Bool.or_eq_true,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,decide_eq_true_eq] at h
      omega
    refine le_trans (add_le_add le_rfl ?_) (update_gain ha u hu j _ _ _ hj ht)
    split
    · next h =>
      rw [if_pos (by omega : u j = (kv.1-i)/2),rate,← Nat.cast_mul]
      exact Spider6053.roundUp _ _ hd
    · split <;> first | exact le_rfl | exact Nat.cast_nonneg _

def indicator (xs : List (ℕ × ℕ)) (target : ℕ) (v : ℕ) (num den : ℕ) : ℚ :=
  if (target,v) ∈ xs then rate num den v else 0

theorem entries_gain {p : Info} (u : ℕ → ℕ) (i j num den v : ℕ)
    (hv : ValidCell p u i j) (hd : 0 < den) (a : Table) (ha : Sized a p.B p.e)
    (xs : List (ℕ × ℕ)) :
    let b := xs.foldl (applyEntry p i j num den) a
    Sized b p.B p.e ∧
      value a u + indicator xs (i+2*u j) v num den ≤ value b u := by
  induction xs generalizing a with
  | nil => simp [ha,indicator]
  | cons kv xs ih =>
    obtain ⟨hsize,hgain⟩ := applyEntry_gain u i j num den hv hd a ha kv
    obtain ⟨hsize',hgain'⟩ := ih _ hsize
    refine ⟨hsize',le_trans ?_ hgain'⟩
    refine le_trans ?_ (add_le_add hgain le_rfl)
    have h₁ : 0 ≤ rate num den kv.2 := div_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    have h₂ : 0 ≤ rate num den v := div_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    by_cases he : (i+2*u j,v) = kv
    · subst kv
      simp only [indicator,List.mem_cons,true_or,if_true]
      split_ifs <;> linarith
    · simp only [indicator,List.mem_cons,he,false_or]
      split_ifs <;> linarith

end NewSpider.Grid
