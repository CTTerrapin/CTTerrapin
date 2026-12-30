import Spider217.Check
import Spider217.Deps

/-! All proof obligations of the checker, independently of its final run. -/
namespace Spider

def Accurate (c : Memo) : Prop :=
  ∀ (n : Nat) (p : Part) (v : Int), c[(n,p)]? = some v → v = coef (formal n) p

theorem accurate_empty : Accurate ∅ := by
  intro n p v hv
  simp at hv

theorem accurate_insert {c : Memo} (hc : Accurate c) (n : Nat) (p : Part) :
    Accurate (c.insert (n,p) (coef (formal n) p)) := by
  intro i q v hv
  rw [Std.HashMap.getElem?_insert] at hv
  split at hv
  · next h =>
    have he : (n,p) = (i,q) := by simpa using h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact (Option.some.inj hv).symm
  · exact hc i q v hv

def ExactBelow (k : Nat) (run : Nat → Part → Memo → Int × Memo) : Prop :=
  ∀ (n : Nat), n < k → ∀ (p : Part) (c : Memo), Accurate c →
    (run n p c).1 = coef (formal n) p ∧ Accurate (run n p c).2

theorem accumulate_ok (n : Nat) (p : Part)
    (run : Nat → Part → Memo → Int × Memo) (hr : ExactBelow n run)
    (ds : List Nat) (hd : ∀ d ∈ ds, d ∈ deps n p)
    (s : Int × Memo) (hc : Accurate s.2) :
    (ds.foldl (accumulate n p run) s).1 =
      s.1 + (ds.map (fun d => (↑(d-1 : Nat) : Int) * coef (formal (n-d)) (prevPart d p))).sum ∧
    Accurate (ds.foldl (accumulate n p run) s).2 := by
  induction ds generalizing s with
  | nil => simpa using hc
  | cons d ds ih =>
    have h := mem_deps (hd d List.mem_cons_self)
    have hlt : n-d < n := by omega
    have res := hr (n-d) hlt (prevPart d p) s.2 hc
    have ha : (accumulate n p run s d).1 =
        s.1 + (↑(d-1 : Nat) : Int) * coef (formal (n-d)) (prevPart d p) := by
      simp only [accumulate, accumulateCore, res.1]
    have hb : Accurate (accumulate n p run s d).2 := res.2
    have hs := ih (fun i hi => hd i (List.mem_cons_of_mem _ hi)) _ hb
    rw [List.foldl_cons, List.map_cons, List.sum_cons, ← Int.add_assoc, ← ha]
    exact hs

theorem lookup_ok (k : Nat) : ExactBelow k (lookup k) := by
  induction k with
  | zero =>
    intro n hn
    omega
  | succ k ih =>
    intro n hn p c hc
    have hr : ExactBelow n (lookup k) := fun m hm => ih m (by omega)
    rw [lookup]
    cases he : c[(n,p)]? with
    | some v => exact ⟨hc _ _ _ he, hc⟩
    | none =>
      have hs := accumulate_ok n p (lookup k) hr (deps n p) (fun _ h => h)
        (sourceVal n p,c) hc
      have hv : ((deps n p).foldl (accumulate n p (lookup k)) (sourceVal n p,c)).1 =
          coef (formal n) p := by
        rw [hs.1, coef_formal n p]
        simp only [sourceVal_eq]
      exact ⟨hv, by
        change Accurate (((deps n p).foldl (accumulate n p (lookup k)) (sourceVal n p,c)).2.insert
          (n,p) ((deps n p).foldl (accumulate n p (lookup k)) (sourceVal n p,c)).1)
        rw [hv]
        exact accurate_insert hs.2 n p⟩

/-- All actual negative coefficients in degrees already processed are covered. -/
def Covers (n : Nat) (h : History) : Prop :=
  h.length = n ∧ ∀ i, i < n → ∀ p, coef (formal i) p < 0 → p ∈ readRow h i

private theorem sum_nonneg_int (xs : List Int) (hs : ∀ z ∈ xs, 0 ≤ z) :
    0 ≤ xs.sum := by
  induction xs with
  | nil => exact le_refl (0 : Int)
  | cons z xs ih =>
    rw [List.sum_cons]
    exact Int.add_nonneg (hs z List.mem_cons_self)
      (ih fun t ht => hs t (List.mem_cons_of_mem z ht))

theorem required {n : Nat} {h : History} (hh : Covers n h) (p : Part)
    (hn : coef (formal n) p < 0) : p ∈ tests h n := by
  by_contra notin
  have srcge : 0 ≤ coef (src n) p := by
    by_contra! hneg
    exact notin (List.mem_append.mpr (.inl (source_neg n p hneg)))
  have rest : 0 ≤ ((deps n p).map (fun d => (↑(d-1 : Nat) : Int) *
        coef (formal (n-d)) (prevPart d p))).sum := by
    apply sum_nonneg_int
    intro z hz
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hz
    obtain ⟨h1,h2,h3⟩ := mem_deps hd
    apply Int.mul_nonneg (Int.ofNat_nonneg _)
    by_contra! hbad
    have lt : n-d < n := by omega
    have hm := hh.2 (n-d) lt _ hbad
    apply notin
    apply List.mem_append.mpr
    right
    apply List.mem_flatMap.mpr
    refine ⟨n-d,List.mem_range.mpr (by omega),List.mem_map.mpr ⟨prevPart d p,hm,?_⟩⟩
    rw [show n-(n-d)=d by omega, h3]
  rw [coef_formal] at hn
  exact (Int.not_lt.mpr (Int.add_nonneg srcge rest)) hn

theorem filter_ok (n : Nat) (todo : List Part) (st : List Part × Memo)
    (hc : Accurate st.2) :
    Accurate (todo.foldl (keepNegative n) st).2 ∧
    ∀ p ∈ st.1 ++ todo, coef (formal n) p < 0 → p ∈ (todo.foldl (keepNegative n) st).1 := by
  induction todo generalizing st with
  | nil => exact ⟨hc,fun p hp _ => by simpa using hp⟩
  | cons p todo ih =>
    have h := lookup_ok (n+1) n (by omega) p st.2 hc
    have aux : Accurate (keepNegative n st p).2 := h.2
    have step := ih _ aux
    rw [List.foldl_cons]
    refine ⟨step.1, ?_⟩
    intro q hq hneg
    apply step.2 q _ hneg
    simp only [List.mem_append, List.mem_cons] at hq
    simp only [keepNegative, h.1, List.mem_append]
    by_cases hp : coef (formal n) p < 0
    · simp only [if_pos hp, List.mem_cons]
      tauto
    · simp only [if_neg hp]
      rcases hq with a | rfl | a
      · exact .inl a
      · exact False.elim (hp hneg)
      · exact .inr a

theorem scan_ok (n : Nat) : Covers n (scan n).1 ∧ Accurate (scan n).2 := by
  induction n with
  | zero =>
    unfold Covers
    rw [scan]
    exact ⟨⟨rfl,fun i hi => False.elim (by omega)⟩,accurate_empty⟩
  | succ n ih =>
    rw [scan]
    cases e : scan n with
    | mk h c =>
      rw [e] at ih
      have hh : Covers n h := ih.1
      have check := filter_ok n (tests h n) ([],c) ih.2
      let row := distinctList ((tests h n).foldl (keepNegative n) ([],c)).1
      refine ⟨?_,check.1⟩
      change Covers (n+1) (h ++ [row])
      refine ⟨by simp [hh.1], ?_⟩
      intro i hi p hp
      unfold readRow
      by_cases lt : i < n
      · rw [List.getElem?_append_left (by rw [hh.1]; exact lt)]
        exact hh.2 i lt p hp
      · have eq : i = n := by omega
        subst i
        rw [List.getElem?_append_right (by rw [hh.1]),hh.1, Nat.sub_self]
        change p ∈ row
        apply (mem_distinctList _ _).mpr
        apply check.2 p _ hp
        exact List.mem_append.mpr (.inr (required hh p hp))

theorem sufficient (cert : check217 = true) : ∀ p, 0 ≤ coef (formal 217) p := by
  intro p
  by_contra! hp
  have h := (scan_ok 218).1.2 217 (by decide) p hp
  have he : readRow (scan 218).1 217 = [] := List.isEmpty_iff.mp cert
  rw [he] at h
  exact List.not_mem_nil h

end Spider
