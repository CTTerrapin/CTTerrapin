import Spider6053.Descent

/-!
# Sufficient certificate obligations for the positive search

The proof separates the all-degree sign and support arguments from the
hypotheses that a particular implementation has to discharge. In particular,
the lower degree bound on a target does not apply to its cutoff ancestors.
-/
namespace Spider6053

open Spider hiding formal

/-- A negative coefficient requires some negative summand at the same key. -/
private theorem negative_term (ts : Terms) (p : Part) (h : coef ts p < 0) :
    ∃ t ∈ ts, t.1 = p ∧ t.2 < 0 := by
  induction ts with
  | nil => exact False.elim (Int.lt_irrefl 0 h)
  | cons t ts ih =>
    obtain ⟨q,v⟩ := t
    rw [coef_cons] at h
    by_cases hv : q = p ∧ v < 0
    · exact ⟨(q,v),List.mem_cons_self,hv⟩
    have htail : coef ts p < 0 := by
      split at h
      · next he =>
        have hv' : ¬ (v < 0) := fun hv' => hv ⟨he,hv'⟩
        omega
      · omega
    obtain ⟨u,hu,he⟩ := ih htail
    exact ⟨u,List.mem_cons_of_mem _ hu,he⟩

private theorem no_nonunits (q : Part) (h : nonunits q = 0) : q.sum = ones q := by
  induction q with
  | nil => rfl
  | cons a q ih =>
    simp only [List.sum_cons,nonunits,ones,List.map_cons] at *
    split at h
    · omega
    · have := ih (by omega)
      split <;> omega

private theorem shifted_size (b n m : Nat) (hm : 3 ≤ m) (hmb : m ≤ b+2)
    (t : Part × Int) (ht : t ∈ shift (n-m) (-1) (pathTerms m)) :
    1 ≤ nonunits t.1 ∧ (b+4 ≤ n → 2 ≤ nonunits t.1) := by
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
  obtain ⟨hw,ho⟩ := path_support m u hu
  have hp : 1 ≤ nonunits u.1 := by
    by_cases h : nonunits u.1 = 0
    · have := no_nonunits _ h
      omega
    · omega
  change 1 ≤ nonunits (addPart (n-m) u.1) ∧ (b+4 ≤ n → 2 ≤ nonunits (addPart (n-m) u.1))
  rw [addPart_nonunits]
  split <;> omega

private theorem negative_source_size (b n : Nat) (hb : 2 ≤ b) (t : Part × Int)
    (ht : t ∈ source b n) (hv : t.2 < 0) :
    1 ≤ nonunits t.1 ∧ (b+4 ≤ n → 2 ≤ nonunits t.1) := by
  simp only [source,List.mem_append] at ht
  rcases ht with (((h | h) | h) | h) | h
  · obtain rfl := List.mem_singleton.mp h
    contradiction
  · split at h
    · obtain rfl := List.mem_singleton.mp h
      contradiction
    · contradiction
  · split at h
    · obtain rfl := List.mem_singleton.mp h
      contradiction
    · contradiction
  · split at h
    · exact shifted_size b n (b+1) (by omega) (by omega) _ h
    · contradiction
  · split at h
    · exact shifted_size b n (b+2) (by omega) (by omega) _ h
    · contradiction

/-- Each negative source term already has a nonunit part. A recursive
shift adds a second, even when the source is at an auxiliary degree. -/
theorem negative_size (b n : Nat) (hb : 2 ≤ b) :
    ∀ t ∈ formal b n, t.2 < 0 → 1 ≤ nonunits t.1 ∧ (b+4 ≤ n → 2 ≤ nonunits t.1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro t ht hv
    unfold formal at ht
    rw [expand] at ht
    rcases List.mem_append.mp ht with h | h
    · exact negative_source_size b n hb t h hv
    obtain ⟨j,hj,hmem⟩ := List.mem_flatMap.mp h
    have hjn := List.mem_range.mp hj
    simp only [dif_pos hjn] at hmem
    split at hmem
    · contradiction
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hmem
      have hu' : u.2 < 0 := by
        apply Int.lt_of_not_ge
        intro he
        exact Int.not_lt.mpr (Int.mul_nonneg (Int.ofNat_nonneg j) he) hv
      have hs := (ih (n-(j+1)) (by omega) u hu hu').1
      change 1 ≤ nonunits (addPart (j+1) u.1) ∧ (b+4 ≤ n → 2 ≤ nonunits (addPart (j+1) u.1))
      rw [addPart_nonunits, if_pos (by omega)]
      omega

/-- Only the two singleton sectors and lengths at least 2 need testing. -/
theorem reduce_search {b n : Nat} (hb : 2 ≤ b) (hn : 2*b+3 ≤ n)
    (h : ∀ p : Part, p.sum = n → ones p ≤ 1 → 2 ≤ nonunits p → 0 ≤ coef (formal b n) p) :
    ∀ p, 0 ≤ coef (formal b n) p := by
  apply reduce_singletons
  intro p ho
  apply Int.le_of_not_gt
  intro hneg
  obtain ⟨t,ht,rfl,hv⟩ := negative_term _ _ hneg
  have hs := (formal_support b n t ht).1
  have hl := (negative_size b n hb t ht hv).2 (by omega)
  exact Int.not_lt.mpr (h _ hs ho hl) hneg

/-- A search can keep extra codes. It must cover the cutoff, cover each
feasible extension that could be negative, and leave this target unflagged.
The direct obligation concerns only target-weight partitions below the cutoff.
These are hypotheses on the candidate sets, not assertions about C++ execution. -/
structure SearchCertificate (b n upper : Nat) (keep : Nat → Part → Prop) : Prop where
  direct : ∀ p : Part, p.sum = n → ones p ≤ 1 → 2 ≤ nonunits p →
    nonunits p < cutoff b → 0 ≤ coef (formal b n) p
  base : ∀ r, r ≤ 1 → ∀ m p, m ≤ upper → ones p = r → nonunits p = cutoff b →
    coef (formal b m) p < 0 → keep r (code b p)
  step : ∀ r, r ≤ 1 → ∀ q d, keep r q → 2 ≤ d → d ≤ b+3 → q.sum + r + d ≤ upper →
    possible b r upper (ins d q) → keep r (ins d q)
  unflagged : ∀ r, r ≤ 1 → ∀ q, keep r q → ¬ flags b r n q

/-- Positive verdict for any search satisfying the coverage obligations. -/
theorem search_sound {b n upper : Nat} {keep : Nat → Part → Prop}
    (hb : 2 ≤ b) (hn : 2*b+3 ≤ n) (hu : n ≤ upper) (cert : SearchCertificate b n upper keep) :
    ∀ p, 0 ≤ coef (formal b n) p := by
  apply reduce_search hb hn
  intro p hw hr hl
  by_cases h : nonunits p < cutoff b
  · exact cert.direct p hw hr hl h
  apply Int.le_of_not_gt
  intro hneg
  obtain ⟨hk,hf⟩ := propagate b (ones p) upper (keep (ones p))
    (cert.base _ hr) (cert.step _ hr) n p hu rfl (by omega) hneg
  exact cert.unflagged _ hr _ hk hf

end Spider6053
