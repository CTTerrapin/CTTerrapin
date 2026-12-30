import SpiderCalc.Terms

/-! Removing a part inverts its insertion, even for unsorted input lists.
The reconstruction test in prevCoef prevents a noncanonical list from
acquiring contributions from a shift that cannot produce it. -/
namespace Spider

theorem mem_addPart (d : Nat) (p : Part) (h : d ≠ 0) : d ∈ addPart d p := by
  simp only [addPart, if_neg h]
  induction p with
  | nil => simp [ins]
  | cons a p ih =>
    rw [ins]
    split <;> simp [ih]

theorem prev_add (d : Nat) (p : Part) : prevPart d (addPart d p) = p := by
  by_cases h : d = 0
  · simp [prevPart, addPart, h]
  simp only [prevPart, addPart, if_neg h]
  induction p with
  | nil => simp [ins]
  | cons a p ih =>
    rw [ins]
    split
    · exact List.erase_cons_head _ _
    · rw [List.erase_cons_tail, ih]
      simp; omega

theorem coef_cons (q : Part) (x : Int) (ts : Terms) (p : Part) :
    coef ((q,x)::ts) p = (if q = p then x else 0) + coef ts p := by
  simp only [coef, List.map_cons, List.sum_cons]

theorem coef_append (xs ys : Terms) (p : Part) :
    coef (xs ++ ys) p = coef xs p + coef ys p := by
  induction xs with
  | nil => simp [coef]
  | cons a xs ih =>
    obtain ⟨q,x⟩ := a
    rw [List.cons_append, coef_cons, ih, coef_cons, Int.add_assoc]

theorem coef_shift (d : Nat) (k : Int) (ts : Terms) (p : Part) :
    coef (shift d k ts) p = k * prevCoef d p (coef ts) := by
  induction ts with
  | nil => simp [prevCoef, shift, coef]
  | cons t ts ih =>
    obtain ⟨q,v⟩ := t
    change coef ((addPart d q,k*v)::shift d k ts) p = _
    rw [coef_cons, ih]
    simp only [prevCoef, coef_cons]
    split
    · next e =>
        subst p
        simp only [prev_add, if_true, Int.mul_add]
    · next h =>
        split
        · next e =>
          have hq : q ≠ prevPart d p := by
            intro eq
            exact h (eq ▸ e)
          rw [if_neg hq, Int.zero_add, Int.zero_add]
        · simp
end Spider
