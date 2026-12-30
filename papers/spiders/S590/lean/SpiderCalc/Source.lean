import SpiderCalc.Coeff

/-! Precompute the two short path expansions in the source. Each hash table
stores full integer coefficients, so multiple occurrences of one partition
are collected before any shifts are applied. -/

namespace Spider

private abbrev Table := Std.HashMap Part Int

private def recordTerm (m : Table) (t : Part × Int) : Table :=
  m.insert t.1 (m.getD t.1 0 + t.2)

private def collectTerms (ts : Terms) : Table := ts.foldl recordTerm ∅

private theorem fold_record (ts : Terms) (m : Table) (p : Part) :
    (ts.foldl recordTerm m).getD p 0 = m.getD p 0 + coef ts p := by
  induction ts generalizing m with
  | nil => simp [coef]
  | cons t ts ih =>
    obtain ⟨q, v⟩ := t
    rw [List.foldl_cons, ih, coef_cons, recordTerm, Std.HashMap.getD_insert]
    by_cases h : q = p <;> simp [h, beq_iff_eq, Int.add_assoc]

private def lookup (m : Table) (p : Part) : Int := m.getD p 0

private theorem lookup_collect (ts : Terms) : lookup (collectTerms ts) = coef ts := by
  funext p
  simp [lookup, collectTerms, fold_record]

private def path22 : Table := collectTerms (pathTerms 22)
private def path23 : Table := collectTerms (pathTerms 23)

/-- Read a shifted path coefficient. Skip removal and reinsertion altogether
when a required nonzero part is absent. -/
private def shifted (m : Table) (d : Nat) (p : Part) : Int :=
  if d = 0 ∨ d ∈ p then prevCoef d p (lookup m) else 0

private theorem shifted_eq (m : Table) (d : Nat) (p : Part) :
    shifted m d p = prevCoef d p (lookup m) := by
  unfold shifted
  split
  · rfl
  · next h =>
    have ne : addPart d (prevPart d p) ≠ p := by
      intro e
      exact h (.inr (e ▸ mem_addPart d _ (fun hd => h (.inl hd))))
    simp [prevCoef, ne]

/-- Source coefficient at any part list, including noncanonical inputs. -/
def sourceVal (n : Nat) (p : Part) : Int :=
  (if addPart n [] = p then 1 else 0) +
  (if 1 ≤ n ∧ addPart (n-1) [1] = p then 1 else 0) +
  (if 2 ≤ n ∧ addPart (n-2) [2] = p then 2 else 0) -
  (if 22 ≤ n then shifted path22 (n-22) p else 0) -
  (if 23 ≤ n then shifted path23 (n-23) p else 0)

private theorem coef_if (c : Prop) [Decidable c] (ts : Terms) (p : Part) :
    coef (if c then ts else []) p = if c then coef ts p else 0 := by
  by_cases h : c <;> simp [h, coef]

private theorem coef_one (d : Nat) (k : Int) (q : Part) (p : Part) :
    coef (shift d k [(q,1)]) p = if addPart d q = p then k else 0 := by
  simp [coef, shift]

private theorem cond_pair (c b : Prop) [Decidable c] [Decidable b] (k : Int) :
    (if c then (if b then k else 0) else 0) = (if c ∧ b then k else 0) := by
  by_cases h : c <;> simp [h]

private theorem cond_neg (c : Prop) [Decidable c] (k : Int) :
    (if c then (-1) * k else 0) = -(if c then k else 0) := by
  by_cases h : c <;> simp [h]

theorem sourceVal_eq (n : Nat) (p : Part) : sourceVal n p = coef (src n) p := by
  have hu : coef (unitPart n) p = if addPart n [] = p then 1 else 0 := by
    simp [coef, unitPart]
  simp only [src, coef_append, hu, coef_if, coef_one, sourceVal, shifted_eq,
    path22, path23, lookup_collect, coef_shift _ _ (pathTerms _), cond_pair,
    cond_neg, Int.sub_eq_add_neg]

/-- Only the two subtracted shifts can give negative source coefficients. -/
def sourceTests (n : Nat) : List Part :=
  (if 22 ≤ n then path22.keys.map (addPart (n-22)) else []) ++
  (if 23 ≤ n then path23.keys.map (addPart (n-23)) else [])

private theorem shifted_missing (m : Table) (d : Nat) (p : Part)
    (c : Prop) [Decidable c]
    (h : p ∉ (if c then m.keys.map (addPart d) else [])) :
    (if c then shifted m d p else 0) = 0 := by
  by_cases hc : c
  · rw [if_pos hc] at h
    rw [if_pos hc, shifted_eq]
    simp only [prevCoef]
    split
    · next e =>
      apply Std.HashMap.getD_eq_fallback
      intro hm
      exact h (List.mem_map.mpr ⟨_, Std.HashMap.mem_keys.mpr hm, e⟩)
    · rfl
  · rw [if_neg hc]

theorem source_neg (n : Nat) (p : Part) (h : coef (src n) p < 0) :
    p ∈ sourceTests n := by
  apply Classical.byContradiction
  intro hn
  rw [sourceTests, List.mem_append] at hn
  rw [← sourceVal_eq, sourceVal,
    shifted_missing path22 (n-22) p (22 ≤ n) (fun h => hn (.inl h)),
    shifted_missing path23 (n-23) p (23 ≤ n) (fun h => hn (.inr h))] at h
  split at h <;> split at h <;> split at h <;> omega

end Spider
