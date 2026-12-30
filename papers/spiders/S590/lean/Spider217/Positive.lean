import Spider217.EVDefs
import Spider217.Wellformed

/-! Collect equal monomials of a signed expression, then turn each nonnegative
integer coefficient into an actual multiplicity. The resulting list is independent
of the ring and of the values assigned to the elementary symmetric functions. -/

namespace Spider
universe u

private theorem collect_ev {R : Type*} [CommRing R] (e : Nat → R)
    (s : Finset Part) (ts : Terms) (hs : ∀ t ∈ ts, t.1 ∈ s) :
    ev e ts = ∑ p ∈ s, (coef ts p : R) * (p.map e).prod := by
  induction ts with
  | nil => simp [ev, coef]
  | cons t ts ih =>
    have ht := hs t List.mem_cons_self
    have htail := ih (fun a h => hs a (List.mem_cons_of_mem _ h))
    have aux (p : Part) :
        (coef (t :: ts) p : R) * (p.map e).prod =
        (if t.1 = p then (t.2 : R) * (p.map e).prod else 0)
        + (coef ts p : R) * (p.map e).prod := by
      by_cases h : t.1 = p <;> simp [coef, h, add_mul]
    simp only [aux, Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos ht, ← htail]
    simp only [ev, List.map_cons, List.sum_cons]

private theorem repeat_ev {R : Type*} [CommRing R] (e : Nat → R)
    (ts : Terms) (hn : ∀ p, 0 ≤ coef ts p) (l : List Part) :
    ((l.flatMap fun p => List.replicate (coef ts p).toNat p).map
      fun p => (p.map e).prod).sum =
    (l.map fun p => (coef ts p : R) * (p.map e).prod).sum := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    have hc : ((coef ts p).toNat : R) = (coef ts p : R) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (hn p)]
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih,
      List.map_replicate, List.sum_replicate, nsmul_eq_mul, hc, List.map_cons,
      List.sum_cons]

/-- A positive elementary expansion, with each monomial represented by one
entry per occurrence. No ring or assignment is used to choose the witness. -/
theorem positive_repr (ts : Terms) (n : Nat)
    (hw : ∀ t ∈ ts, t.1.sum = n ∧ 0 ∉ t.1)
    (hn : ∀ p, 0 ≤ coef ts p) :
    ∃ ns : List Part, (∀ p ∈ ns, p.sum = n ∧ 0 ∉ p) ∧
      ∀ {R : Type u} [CommRing R] (e : Nat → R),
      ev e ts = (ns.map fun p => (p.map e).prod).sum := by
  let s := (ts.map Prod.fst).toFinset
  refine ⟨s.toList.flatMap (fun p => List.replicate (coef ts p).toNat p), ?_, ?_⟩
  · intro p hp
    obtain ⟨q, hq, h⟩ := List.mem_flatMap.mp hp
    have hpq := (List.mem_replicate.mp h).2
    subst p
    have hm : q ∈ ts.map Prod.fst := List.mem_toFinset.mp (Finset.mem_toList.mp hq)
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hm
    exact hw t ht
  · intro R _ e
    have hs : ∀ t ∈ ts, t.1 ∈ s := fun t h =>
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨t, h, rfl⟩)
    rw [collect_ev e s ts hs, repeat_ev e ts hn, ← List.sum_toFinset _ s.nodup_toList,
      Finset.toList_toFinset]

end Spider
