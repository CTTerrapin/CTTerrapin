import SpiderCalc.Terms

/-! Homogeneity of every term in the formal expansion. -/

namespace Spider

private def Valid (n : Nat) (ts : Terms) : Prop :=
  ∀ t ∈ ts, t.1.sum = n ∧ 0 ∉ t.1

private theorem zero_free_ins (d : Nat) (hd : d ≠ 0) (p : Part) (hp : 0 ∉ p) :
    0 ∉ ins d p := by
  induction p with
  | nil => simpa [ins] using Ne.symm hd
  | cons a as ih =>
    have h : 0 ≠ a ∧ 0 ∉ as := by simpa using hp
    unfold ins
    split
    · simpa [hp] using Ne.symm hd
    · simp [h.1, ih h.2]

private theorem sum_inserted (d : Nat) (p : Part) : (ins d p).sum = d + p.sum := by
  induction p with
  | nil => simp [ins]
  | cons a as ih =>
    unfold ins
    split
    · rfl
    · simp only [List.sum_cons, ih]
      omega

private theorem valid_shift {ts : Terms} {m n d : Nat} (k : Int)
    (ht : Valid m ts) (h : d + m = n) : Valid n (shift d k ts) := by
  intro t hmem
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hmem
  obtain ⟨hs, hz⟩ := ht u hu
  change (addPart d u.1).sum = n ∧ 0 ∉ addPart d u.1
  by_cases hd : d = 0
  · subst d
    simp [addPart, hs, hz, ← h]
  · rw [addPart, if_neg hd, sum_inserted, hs]
    exact ⟨h, zero_free_ins d hd _ hz⟩

private theorem valid_unit (n : Nat) : Valid n (unitPart n) := by
  intro t h
  obtain rfl := List.mem_singleton.mp h
  by_cases hn : n = 0
  · subst n
    simp [addPart]
  · simp [addPart, hn, ins, Ne.symm hn]

private theorem valid_expansion (s : Nat → Terms) (hs : ∀ n, Valid n (s n))
    (n : Nat) : Valid n (expand s n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [expand]
    intro t ht
    rcases List.mem_append.mp ht with h | h
    · exact hs n t h
    obtain ⟨j, hmem, hj⟩ := List.mem_flatMap.mp h
    have hjn := List.mem_range.mp hmem
    simp only [dif_pos hjn] at hj
    split at hj
    · contradiction
    · exact valid_shift (j : Int) (ih (n - (j+1)) (by omega))
        (d := j+1) (by omega) t hj

private theorem valid_source (n : Nat) : Valid n (src n) := by
  intro t ht
  simp only [src, List.mem_append] at ht
  rcases ht with (((h | h) | h) | h) | h
  · exact valid_unit n t h
  · split at h
    · exact valid_shift (m := 1) (d := n-1) (ts := [([1],1)]) 1
        (by simp [Valid]) (by omega) t h
    · contradiction
  · split at h
    · exact valid_shift (m := 2) (d := n-2) (ts := [([2],1)]) 2
        (by simp [Valid]) (by omega) t h
    · contradiction
  · split at h
    · exact valid_shift (d := n-22) (-1) (valid_expansion unitPart valid_unit 22)
        (by omega) t h
    · contradiction
  · split at h
    · exact valid_shift (d := n-23) (-1) (valid_expansion unitPart valid_unit 23)
        (by omega) t h
    · contradiction

/-- Each formal monomial has weight n and only positive indices. -/
theorem wf_formal (n : Nat) : ∀ t ∈ formal n, t.1.sum = n ∧ 0 ∉ t.1 :=
  valid_expansion src valid_source n

end Spider
