import Spider6053.General
import SpiderCalc.Coeff

/-!
# Length cutoff and negative predecessors, for every middle leg

We work on the signed term lists themselves. No assumption that a partition
is sorted is needed. Inserting a zero index is the identity, so the same
argument covers both endpoint shifts at degrees b+1 and b+2.
-/
namespace Spider6053
open Spider

/-- Number of copies of 1. -/
def ones (p : Part) : Nat := (p.map (fun d => if d = 1 then 1 else 0)).sum

/-- Number of parts of size at least 2. -/
def nonunits (p : Part) : Nat := (p.map (fun d => if 2 ≤ d then 1 else 0)).sum

/-- Length at which propagation starts, counting nonunit parts only. -/
def cutoff (b : Nat) : Nat := (b+2)/2 + 1

theorem weight_bound (p : Part) : ones p + 2 * nonunits p ≤ p.sum := by
  induction p with
  | nil => simp [ones, nonunits]
  | cons a p ih =>
    simp only [ones, nonunits, List.map_cons, List.sum_cons] at *
    split <;> split <;> omega

theorem above_window (b : Nat) (p : Part) (h : cutoff b ≤ nonunits p) :
    b+2 < p.sum - ones p := by
  have := weight_bound p
  unfold cutoff at h
  omega

private theorem ins_score (f : Nat → Nat) (d : Nat) (p : Part) :
    ((ins d p).map f).sum = f d + (p.map f).sum := by
  induction p with
  | nil => simp [ins]
  | cons a p ih =>
    rw [ins]
    split
    · rfl
    simp only [List.map_cons, List.sum_cons, ih]
    omega

theorem addPart_sum (d : Nat) (p : Part) :
    (addPart d p).sum = d + p.sum := by
  by_cases h : d = 0
  · simp [addPart, h]
  simpa [addPart, h] using ins_score id d p

theorem addPart_ones (d : Nat) (p : Part) :
    ones (addPart d p) = (if d = 1 then 1 else 0) + ones p := by
  by_cases h : d = 0
  · simp [addPart, h]
  simp only [ones, addPart, if_neg h, ins_score]

theorem addPart_nonunits (d : Nat) (p : Part) :
    nonunits (addPart d p) = (if 2 ≤ d then 1 else 0) + nonunits p := by
  by_cases h : d = 0
  · simp [addPart, h]
  simp only [nonunits, addPart, if_neg h, ins_score]

private def Bounded (n r : Nat) (ts : Terms) : Prop :=
  ∀ t ∈ ts, t.1.sum = n ∧ ones t.1 ≤ r

private theorem bounded_unit (n : Nat) : Bounded n 1 (unitPart n) := by
  intro t ht
  obtain rfl := List.mem_singleton.mp ht
  change (addPart n []).sum = n ∧ ones (addPart n []) ≤ 1
  rw [addPart_sum, addPart_ones]
  simp only [List.sum_nil, Nat.add_zero, ones, List.map_nil]
  split <;> simp

private theorem bounded_shift {d m n r r' : Nat} {ts : Terms}
    (h : Bounded m r ts) (hn : d + m = n)
    (hr : (if d = 1 then 1 else 0) + r ≤ r') (z : Int) :
    Bounded n r' (shift d z ts) := by
  intro t ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  obtain ⟨hs, ho⟩ := h u hu
  change (addPart d u.1).sum = n ∧ ones (addPart d u.1) ≤ r'
  rw [addPart_sum, addPart_ones, hs]
  omega

private theorem bounded_expand (s : Nat → Terms) (r : Nat) (hs : ∀ n, Bounded n r (s n))
    (n : Nat) : Bounded n r (expand s n) := by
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
    · exact bounded_shift (d := j+1) (ih (n-(j+1)) (by omega)) (by omega)
        (by split <;> omega) j t hj

theorem path_support (n : Nat) :
    ∀ t ∈ pathTerms n, t.1.sum = n ∧ ones t.1 ≤ 1 :=
  bounded_expand unitPart 1 bounded_unit n

/-- Both subtracted path terms obey the cutoff, including a zero shift. -/
theorem shifted_path_length (b m d : Nat) (hm : m ≤ b+2) (k : Int) :
    ∀ t ∈ shift d k (pathTerms m), nonunits t.1 ≤ cutoff b := by
  intro t ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  have hs := (path_support m u hu).1
  have hw := weight_bound u.1
  change nonunits (addPart d u.1) ≤ cutoff b
  rw [addPart_nonunits, cutoff]
  split <;> omega

private theorem short_shift (b n m : Nat) (hm : m ≤ b+2) (k : Int)
    (ts : Terms) (hs : Bounded m 1 ts) :
    ∀ t ∈ (if m ≤ n then shift (n-m) k ts else []),
      t.1.sum = n ∧ ones t.1 ≤ 2 ∧ nonunits t.1 ≤ cutoff b := by
  intro t ht
  split at ht
  · have h := bounded_shift (n := n) (r' := 2) (d := n-m) hs (by omega)
      (by split <;> omega) k t ht
    refine ⟨h.1,h.2,?_⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    have hw := weight_bound u.1
    have he := (hs u hu).1
    change nonunits (addPart (n-m) u.1) ≤ cutoff b
    rw [addPart_nonunits, cutoff]
    split <;> omega
  · contradiction

/-- All five source summands satisfy the length cutoff. -/
theorem source_support (b n : Nat) :
    ∀ t ∈ source b n, t.1.sum = n ∧ ones t.1 ≤ 2 ∧ nonunits t.1 ≤ cutoff b := by
  intro t ht
  simp only [source, List.mem_append] at ht
  rcases ht with (((h | h) | h) | h) | h
  · have hs := bounded_unit n t h
    refine ⟨hs.1, Nat.le_trans hs.2 (by decide), ?_⟩
    obtain rfl := List.mem_singleton.mp h
    change nonunits (addPart n []) ≤ cutoff b
    rw [addPart_nonunits, cutoff]
    have hnil : nonunits [] = 0 := rfl
    split <;> omega
  · exact short_shift b n 1 (by omega) 1 [([1],1)] (by simp [Bounded, ones]) t h
  · exact short_shift b n 2 (by omega) 2 [([2],1)] (by simp [Bounded, ones]) t h
  · exact short_shift b n (b+1) (by omega) (-1) _ (path_support (b+1)) t h
  · exact short_shift b n (b+2) (by omega) (-1) _ (path_support (b+2)) t h

theorem formal_support (b n : Nat) : ∀ t ∈ formal b n, t.1.sum = n ∧ ones t.1 ≤ 2 := by
  apply bounded_expand (source b) 2
  intro m t ht
  have h := source_support b m t ht
  exact ⟨h.1, h.2.1⟩

private theorem absent {ts : Terms} {p : Part} (h : ∀ t ∈ ts, t.1 ≠ p) :
    coef ts p = 0 := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨h₁,h₂⟩ := List.forall_mem_cons.mp h
    obtain ⟨q,z⟩ := t
    rw [coef_cons, if_neg h₁, ih h₂, Int.zero_add]

theorem singleton_vanish (b n : Nat) (p : Part) (h : 3 ≤ ones p) :
    coef (formal b n) p = 0 := by
  apply absent
  intro t ht he
  have h₁ := (formal_support b n t ht).2
  rw [he] at h₁
  omega

theorem source_vanish (b n : Nat) (p : Part) (h : cutoff b < nonunits p) :
    coef (source b n) p = 0 := by
  apply absent
  intro t ht he
  have h₁ := (source_support b n t ht).2.2
  rw [he] at h₁
  omega

private theorem neg_flat (js : List Nat) (f : Nat → Terms) (p : Part)
    (h : coef (js.flatMap f) p < 0) : ∃ j ∈ js, coef (f j) p < 0 := by
  induction js with
  | nil => exact False.elim ((Int.lt_irrefl 0) h)
  | cons j js ih =>
    rw [List.flatMap_cons, coef_append] at h
    by_cases hj : coef (f j) p < 0
    · exact ⟨j, List.mem_cons_self, hj⟩
    obtain ⟨i, hi, hi'⟩ := ih (by omega)
    exact ⟨i, List.mem_cons_of_mem _ hi, hi'⟩

/-- A negative coefficient strictly past the cutoff loses a nonunit part
and gives a negative coefficient in the lower degree. -/
theorem descend (b n : Nat) (p : Part)
    (hl : cutoff b < nonunits p) (h : coef (formal b n) p < 0) :
    ∃ d q, 2 ≤ d ∧ d ≤ n ∧ addPart d q = p ∧ ones q = ones p ∧
      nonunits q + 1 = nonunits p ∧ coef (formal b (n-d)) q < 0 := by
  unfold formal at h
  rw [expand, coef_append, source_vanish b n p hl, Int.zero_add] at h
  obtain ⟨j,hj,hneg⟩ := neg_flat _ _ _ h
  have hjn := List.mem_range.mp hj
  simp only [dif_pos hjn] at hneg
  split at hneg
  · exact False.elim ((Int.lt_irrefl 0) hneg)
  · next hj0 =>
    rw [coef_shift] at hneg
    simp only [prevCoef] at hneg
    split at hneg
    · next he =>
      have h2 : 2 ≤ j+1 := by omega
      refine ⟨j+1, prevPart (j+1) p, h2, hjn, he, ?_, ?_, ?_⟩
      · have ho := congrArg ones he
        rw [addPart_ones, if_neg (by omega), Nat.zero_add] at ho
        exact ho
      · have hw := congrArg nonunits he
        rw [addPart_nonunits, if_pos h2, Nat.add_comm] at hw
        exact hw
      · apply Int.lt_of_not_ge
        intro hn
        exact Int.not_lt.mpr (Int.mul_nonneg (Int.ofNat_nonneg j) hn) hneg
    · rw [Int.mul_zero] at hneg
      omega

/-- Repeating descent reaches a negative partition exactly at the cutoff.
Its nonunit weight is above the cut window even at auxiliary degrees. -/
theorem ancestor (b n : Nat) (p : Part)
    (hl : cutoff b ≤ nonunits p) (h : coef (formal b n) p < 0) :
    ∃ m q, m ≤ n ∧ ones q = ones p ∧ nonunits q = cutoff b ∧
      b+2 < q.sum - ones q ∧ coef (formal b m) q < 0 := by
  induction n using Nat.strongRecOn generalizing p with
  | ind n ih =>
    by_cases he : nonunits p = cutoff b
    · exact ⟨n,p,Nat.le_refl _,rfl,he,above_window b p hl,h⟩
    obtain ⟨d,q,hd,hdn,_,ho,hq,hn⟩ := descend b n p (by omega) h
    obtain ⟨m,r,hm,hr,hc,hw,hrn⟩ := ih (n-d) (by omega) q (by omega) hn
    exact ⟨m,r,by omega,hr.trans ho,hc,hw,hrn⟩

/-! ## Capping large parts and propagating candidate lists -/

/-- Nonunit parts in increasing order, with the symbol b+3 for values > b+2.
The singleton count is maintained separately. -/
def code (b : Nat) : Part → Part
  | [] => []
  | d::p => if 2 ≤ d then ins (min d (b+3)) (code b p) else code b p

private theorem ins_comm (e d : Nat) (p : Part) :
    ins e (ins d p) = ins d (ins e p) := by
  by_cases he : e = d
  · rw [he]
  induction p with
  | nil =>
    simp only [ins]
    split <;> split <;> first | rfl | omega
  | cons a p ih =>
    simp only [ins]
    split <;> split <;> simp only [ins, ih] <;>
      repeat' first | rfl | omega | split

theorem code_add (b d : Nat) (p : Part) (hd : 2 ≤ d) :
    code b (addPart d p) = ins (min d (b+3)) (code b p) := by
  rw [addPart, if_neg (by omega)]
  induction p with
  | nil => simp [ins, code, hd]
  | cons a p ih =>
    rw [ins]
    split
    · rw [code, if_pos hd]
    · rw [code, code, ih]
      split
      · exact ins_comm _ _ _
      · rfl

private theorem ins_total (d : Nat) (p : Part) :
    (ins d p).sum = d + p.sum := by
  simpa using ins_score id d p

/-- The represented minimum is no greater than the actual degree. -/
theorem code_minimum (b : Nat) (p : Part) :
    (code b p).sum + ones p ≤ p.sum := by
  induction p with
  | nil => simp [code,ones]
  | cons d p ih =>
    simp only [code, ones, List.map_cons, List.sum_cons] at *
    split
    · rw [ins_total]
      split <;> omega
    · split <;> omega

private theorem mem_ins (x d : Nat) (p : Part) :
    x ∈ ins d p ↔ x = d ∨ x ∈ p := by
  induction p with
  | nil => simp [ins]
  | cons a p ih =>
    rw [ins]
    split
    · exact List.mem_cons
    · simp only [List.mem_cons, ih]
      exact or_left_comm

/-- Without a large-part symbol, a code realizes just its minimum. -/
theorem code_exact (b : Nat) (p : Part) (h : b+3 ∉ code b p) :
    (code b p).sum + ones p = p.sum := by
  induction p with
  | nil => rfl
  | cons d p ih =>
    rw [code] at h ⊢
    simp only [ones, List.map_cons, List.sum_cons] at *
    split at h
    · next hd =>
      rw [if_pos hd, ins_total]
      rw [mem_ins] at h
      have hn : b+3 ≠ min d (b+3) := fun he => h (.inl he)
      have := ih (fun he => h (.inr he))
      split <;> omega
    · next hd =>
      rw [if_neg hd]
      have := ih h
      split <;> omega

private theorem negative_weight (b n : Nat) (p : Part)
    (hn : coef (formal b n) p < 0) : p.sum = n := by
  apply Classical.byContradiction
  intro he
  have hz : coef (formal b n) p = 0 := by
    apply absent
    intro t ht ht'
    exact he (ht' ▸ (formal_support b n t ht).1)
  omega

/-- A degree consistent with a candidate's minimum and its large-part symbol. -/
def flags (b r n : Nat) (q : Part) : Prop :=
  q.sum + r ≤ n ∧ (b+3 ∈ q ∨ q.sum + r = n)

theorem code_flags (b n : Nat) (p : Part) (hn : coef (formal b n) p < 0) :
    flags b (ones p) n (code b p) := by
  rw [← negative_weight b n p hn]
  refine ⟨code_minimum b p, ?_⟩
  by_cases hm : b+3 ∈ code b p
  · exact .inl hm
  · exact .inr (code_exact b p hm)

/-- A score test may discard a code only when it cannot represent a negative
coefficient in the given singleton sector up to the upper degree. -/
def possible (b r upper : Nat) (q : Part) : Prop :=
  ∃ n p, n ≤ upper ∧ ones p = r ∧ code b p = q ∧ coef (formal b n) p < 0

/-- Conditional completeness of propagation. The hypotheses express the two
obligations of the search: retain the unresolved starting codes at the cutoff,
and retain each feasible extension unless its whole class is certified. -/
theorem propagate (b r upper : Nat) (keep : Part → Prop)
    (base : ∀ n p, n ≤ upper → ones p = r → nonunits p = cutoff b →
      coef (formal b n) p < 0 → keep (code b p))
    (step : ∀ q d, keep q → 2 ≤ d → d ≤ b+3 → q.sum + r + d ≤ upper →
      possible b r upper (ins d q) → keep (ins d q))
    (n : Nat) (p : Part) (hu : n ≤ upper) (hr : ones p = r)
    (hl : cutoff b ≤ nonunits p) (hn : coef (formal b n) p < 0) :
    keep (code b p) ∧ flags b r n (code b p) := by
  induction n using Nat.strongRecOn generalizing p with
  | ind n ih =>
    have hf := code_flags b n p hn
    rw [hr] at hf
    refine ⟨?_, hf⟩
    by_cases h : nonunits p = cutoff b
    · exact base n p hu hr h hn
    obtain ⟨d,q,hd,hdn,he,ho,hq,hneg⟩ := descend b n p (by omega) hn
    have hk := (ih (n-d) (by omega) q (by omega) (ho.trans hr) (by omega) hneg).1
    have ec : code b p = ins (min d (b+3)) (code b q) := by
      rw [← he, code_add b d q hd]
    rw [ec]
    apply step _ _ hk (by omega) (by omega)
    · have hmin := hf.1
      rw [ec, ins_total] at hmin
      omega
    · exact ⟨n,p,hu,hr,ec,hn⟩

/-! ## The cut window for two singletons -/

private theorem prefix_gap (p : Part) (hp : ∀ d ∈ p, 2 ≤ d)
    (i j : Nat) (hij : i < j) (hj : j ≤ p.length) :
    (p.take i).sum + 2 ≤ (p.take j).sum := by
  induction p generalizing i j with
  | nil => simp at hj; omega
  | cons d p ih =>
    obtain ⟨hd,ht⟩ := List.forall_mem_cons.mp hp
    cases j with
    | zero => omega
    | succ j =>
      simp only [List.length_cons, Nat.succ_le_succ_iff] at hj
      cases i with
      | zero => simp only [List.take_zero, List.sum_nil, List.take_succ_cons,
          List.sum_cons]; omega
      | succ i =>
        have h := ih ht i j (by omega) hj
        simp only [List.take_succ_cons, List.sum_cons]
        omega

/-- In any ordering of labelled parts of sizes at least two there is at most
one prefix hitting b or b+1. Those are exactly the two short-side weights
after one singleton has been assigned to each factor. -/
theorem prefix_unique (b : Nat) (p : Part) (hp : ∀ d ∈ p, 2 ≤ d)
    (i j : Nat) (hi : i ≤ p.length) (hj : j ≤ p.length)
    (hit_i : (p.take i).sum = b ∨ (p.take i).sum = b+1)
    (hit_j : (p.take j).sum = b ∨ (p.take j).sum = b+1) : i = j := by
  by_cases h : i < j
  · have := prefix_gap p hp i j h hj
    omega
  by_cases h' : j < i
  · have := prefix_gap p hp j i h' hi
    omega
  omega

/-! ## Two singletons without probability

Compare the two-singleton sector with a path carrying one extra singleton.
At degrees b+2 and b+3 a subtracted path cancels this comparison exactly.
Every recursive step drops at least two degrees, so no cancellation depends
on the other cancellation. All later terms then have nonnegative sign.
-/

private def branch (f : Nat → Terms) (n j : Nat) : Terms :=
  if j = 0 then [] else shift (j+1) j (f (n-(j+1)))

private def branches (f : Nat → Terms) (n : Nat) :=
  (List.range n).flatMap (branch f n)

private theorem expand_split (s : Nat → Terms) (n : Nat) :
    expand s n = s n ++ branches (expand s) n := by
  rw [expand, branches, List.flatMap_def, List.flatMap_def]
  apply congrArg (s n ++ ·)
  apply congrArg List.flatten
  apply List.map_congr_left
  intro j hj
  rw [dif_pos (List.mem_range.mp hj)]
  rfl

private def extra (n : Nat) : Terms :=
  if 1 ≤ n then shift (n-1) 1 [([1],1)] else []

private def added : Nat → Terms
  | 0 => []
  | n+1 => shift 1 1 (pathTerms n)

private theorem commute_one (j : Nat) (ts : Terms) :
    shift 1 1 (shift (j+1) j ts) = shift (j+1) j (shift 1 1 ts) := by
  simp only [shift, List.map_map, Function.comp_def, Int.one_mul, addPart,
    Nat.one_ne_zero, Nat.succ_ne_zero, if_false]
  apply List.map_congr_left
  intro t _
  rw [ins_comm]

private theorem added_split (n : Nat) :
    added n = extra n ++ branches added n := by
  cases n with
  | zero => rfl
  | succ n =>
    have he : shift 1 1 (unitPart n) = extra (n+1) := by
      cases n with
      | zero => rfl
      | succ n =>
        simp only [unitPart, extra, Nat.succ_sub_one, Nat.succ_pos, if_true,
          shift, List.map_cons, List.map_nil, Int.one_mul, addPart,
          Nat.one_ne_zero, Nat.succ_ne_zero, if_false]
        rw [ins_comm]
        rfl
    rw [added, pathTerms, expand_split]
    have hs (ts us : Terms) : shift 1 1 (ts ++ us) = shift 1 1 ts ++ shift 1 1 us := by
      simp [shift]
    rw [hs,he,branches,branches,List.range_succ,List.flatMap_append,List.flatMap_singleton]
    have hh : branch added (n+1) n = [] := by
      unfold branch
      split
      · rfl
      · rw [Nat.sub_self, added]; rfl
    rw [hh,List.append_nil]
    apply congrArg (extra (n+1) ++ ·)
    rw [shift, List.map_flatMap, List.flatMap_def, List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro j hj
    have hjn := List.mem_range.mp hj
    change shift 1 1 (branch (expand unitPart) n j) = branch added (n+1) j
    rw [branch, branch]
    split
    · rfl
    · rw [show n+1-(j+1) = n-(j+1)+1 by omega, added, commute_one]
      rfl

private theorem shifted_two (m n : Nat) (p : Part) (ho : ones p = 2) :
    coef (if m ≤ n then shift (n-m) (-1) (pathTerms m) else []) p =
      if n = m+1 then -coef (added n) p else 0 := by
  by_cases h : n = m+1
  · subst n
    rw [if_pos (by omega), if_pos rfl, Nat.add_sub_cancel_left, added, coef_shift, coef_shift]
    simp
  rw [if_neg h]
  split
  · apply absent
    intro t ht he
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
    have hu' := (path_support m u hu).2
    change addPart (n-m) u.1 = p at he
    rw [← he, addPart_ones] at ho
    split at ho <;> omega
  · rfl

private theorem source_two (b n : Nat) (p : Part) (ho : ones p = 2) :
    coef (source b n) p = coef (extra n) p -
      (if n = b+2 ∨ n = b+3 then coef (added n) p else 0) := by
  have hu : coef (unitPart n) p = 0 := by
    apply absent
    intro t ht he
    have ht' := (bounded_unit n t ht).2
    rw [he] at ht'
    omega
  have he : coef (if 2 ≤ n then shift (n-2) 2 [([2],1)] else []) p = 0 := by
    split
    · apply absent
      intro t ht h
      obtain ⟨u,h₁,rfl⟩ := List.mem_map.mp ht
      obtain rfl := List.mem_singleton.mp h₁
      change addPart (n-2) [2] = p at h
      rw [← h, addPart_ones] at ho
      have hz : ones [2] = 0 := rfl
      split at ho <;> omega
    · rfl
  simp only [source, coef_append, hu, he, extra, shifted_two _ n p ho]
  split <;> split <;> split <;> omega

private theorem extra_nonneg (n : Nat) (p : Part) : 0 ≤ coef (extra n) p := by
  unfold extra
  split
  · simp only [shift, List.map_cons, List.map_nil, coef_cons, Int.one_mul]
    have h : coef [] p = 0 := rfl
    split <;> omega
  · exact Int.le_refl 0

private theorem branch_eq (f g : Nat → Terms) (n : Nat) (p : Part) (ho : ones p = 2)
    (ih : ∀ m, m+2 ≤ n → ∀ q, ones q = 2 → coef (f m) q = coef (g m) q) :
    coef (branches f n) p = coef (branches g n) p := by
  have hgen (js : List Nat) (hs : ∀ j ∈ js, j < n) :
      coef (js.flatMap (branch f n)) p = coef (js.flatMap (branch g n)) p := by
    induction js with
    | nil => rfl
    | cons j js ht =>
      obtain ⟨hj,hjs⟩ := List.forall_mem_cons.mp hs
      rw [List.flatMap_cons,List.flatMap_cons,coef_append,coef_append,ht hjs,branch,branch]
      split
      · rfl
      · rw [coef_shift, coef_shift]
        simp only [prevCoef]
        split
        · next he =>
          rw [← he, addPart_ones] at ho
          rw [ih _ (by omega) _ (by split at ho <;> omega)]
        · rfl
  exact hgen _ (fun _ h => List.mem_range.mp h)

private theorem branches_nonneg (f : Nat → Terms) (n : Nat) (p : Part) (ho : ones p = 2)
    (ih : ∀ m, m < n → ∀ q, ones q = 2 → 0 ≤ coef (f m) q) :
    0 ≤ coef (branches f n) p := by
  apply Int.le_of_not_gt
  intro hn
  obtain ⟨j,hj,hneg⟩ := neg_flat (List.range n) (branch f n) _ hn
  have hjn := List.mem_range.mp hj
  rw [branch] at hneg
  split at hneg
  · exact (Int.lt_irrefl 0) hneg
  · rw [coef_shift] at hneg
    simp only [prevCoef] at hneg
    apply Int.not_lt.mpr _ hneg
    apply Int.mul_nonneg (Int.ofNat_nonneg j)
    split
    · next he =>
      rw [← he, addPart_ones] at ho
      exact ih _ (by omega) _ (by split at ho <;> omega)
    · exact Int.le_refl 0

private theorem before_cuts (b n : Nat) (h : n ≤ b+1) (p : Part) (ho : ones p = 2) :
    coef (formal b n) p = coef (added n) p := by
  induction n using Nat.strongRecOn generalizing p with
  | ind n ih =>
    have hb : coef (branches (formal b) n) p = coef (branches added n) p :=
      branch_eq _ _ n p ho (fun m hm q hq => ih m (by omega) (by omega) q hq)
    have hf : formal b n = source b n ++ branches (formal b) n := expand_split _ _
    rw [hf, added_split, coef_append, coef_append, hb, source_two b n p ho,
      if_neg (by omega), Int.sub_zero]

/-- The two-singleton sector is nonnegative at every degree, including all
the auxiliary degrees below the first target. -/
theorem two_nonneg (b n : Nat) (p : Part) (ho : ones p = 2) :
    0 ≤ coef (formal b n) p := by
  induction n using Nat.strongRecOn generalizing p with
  | ind n ih =>
    have hf : formal b n = source b n ++ branches (formal b) n := expand_split _ _
    rw [hf, coef_append, source_two b n p ho]
    split
    · next h =>
      have hb : coef (branches (formal b) n) p = coef (branches added n) p :=
        branch_eq _ _ n p ho (fun m hm q hq => before_cuts b m (by omega) q hq)
      rw [hb, added_split, coef_append]
      omega
    · rw [Int.sub_zero]
      exact Int.add_nonneg (extra_nonneg n p) (branches_nonneg _ _ _ ho ih)

/-- It suffices to test the two singleton counts 0 and 1. -/
theorem reduce_singletons (b n : Nat)
    (h : ∀ p, ones p ≤ 1 → 0 ≤ coef (formal b n) p) :
    ∀ p, 0 ≤ coef (formal b n) p := by
  intro p
  by_cases h₁ : ones p ≤ 1
  · exact h p h₁
  by_cases h₂ : ones p = 2
  · exact two_nonneg b n p h₂
  rw [singleton_vanish b n p (by omega)]
  exact Int.le_refl 0

end Spider6053
