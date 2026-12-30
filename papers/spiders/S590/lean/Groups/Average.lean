import Groups.Defs

/-! A combinatorial averaging identity by insertion of one unknown label.
No distinctness of part sizes is needed. For a fixed ordering of m labels and
a given prefix size h, there are h positions placing the added label inside the
prefix and m+1-h positions placing it outside. The binomial weights exactly
cancel those counts after averaging. -/
namespace G45
open Finset
def Sym (f : List ℕ → List ℕ → ℚ) :=
  ∀ (a b c d : List ℕ), a.Perm b → c.Perm d → f a c = f b d

def splitEval (f : List ℕ → List ℕ → ℚ) (Y : List ℕ) : ℚ :=
  ((cuts Y).map (fun q => f q.1 q.2)).sum

private def prefixEval (f : List ℕ → List ℕ → ℚ) (m : ℕ) (Y : List ℕ) : ℚ :=
  ∑ i ∈ range (m+1), (m.choose i : ℚ) * f (Y.take i) (Y.drop i)

private def place (x : ℕ) (Y : List ℕ) (t : ℕ) : List ℕ :=
  Y.take t ++ x :: Y.drop t

private theorem place_perm (x : ℕ) (Y : List ℕ) (t : ℕ) :
    (place x Y t).Perm (x :: Y) := by
  unfold place
  apply List.perm_middle.trans
  rw [List.take_append_drop]

private theorem inside (x : ℕ) (Y : List ℕ) (i t : ℕ) (ht : t < i) (hl : t ≤ Y.length) :
    ((place x Y t).take i).Perm (x :: Y.take (i-1)) ∧
       (place x Y t).drop i = Y.drop (i-1) := by
  have he : i = (Y.take t).length + ((i-1-t)+1) := by
    rw [List.length_take, min_eq_left hl]
    omega
  have he' : i-1=t+(i-1-t) := by omega
  unfold place
  constructor
  · conv => lhs; rw [he, List.take_append,List.take_succ_cons]
    apply List.perm_middle.trans
    conv => rhs; rw [he', List.take_add]
  · conv => lhs; rw [he, List.drop_append,List.drop_succ_cons,List.drop_drop, ← he']

private theorem outside (x : ℕ) (Y : List ℕ) (i t : ℕ) (ht : i ≤ t) (hl : t ≤ Y.length) :
    (place x Y t).take i = Y.take i ∧
       ((place x Y t).drop i).Perm (x :: Y.drop i) := by
  have hg : i ≤ (Y.take t).length := by rw [List.length_take]; omega
  unfold place
  rw [List.take_append_of_le_length hg,List.drop_append_of_le_length hg,
    List.take_take,min_eq_left ht]
  refine ⟨rfl,List.perm_middle.trans ?_⟩
  rw [← List.drop_append_of_le_length hg, List.take_append_drop]

private theorem split_places (f : List ℕ → List ℕ → ℚ) (hf : Sym f)
    (x : ℕ) (Y : List ℕ) (m i : ℕ) (hm : Y.length = m) (hi : i ≤ m+1) :
    (∑ t ∈ range (m+1), f ((place x Y t).take i) ((place x Y t).drop i)) =
    (i : ℚ) * f (x::Y.take (i-1)) (Y.drop (i-1)) +
    ((m+1-i : ℕ) : ℚ) * f (Y.take i) (x::Y.drop i) := by
  conv => lhs; rw [show m+1=i+(m+1-i) by omega, sum_range_add]
  have h₁ : (∑ t ∈ range i, f ((place x Y t).take i) ((place x Y t).drop i)) =
      ∑ _t ∈ range i, f (x::Y.take (i-1)) (Y.drop (i-1)) := by
    apply sum_congr rfl
    intro t ht
    obtain ⟨hl,hr⟩ := inside x Y i t (mem_range.mp ht) (by have := mem_range.mp ht; omega)
    rw [hr]
    exact hf _ _ _ _ hl (List.Perm.refl _)
  have h₂ : (∑ t ∈ range (m+1-i), f ((place x Y (i+t)).take i) ((place x Y (i+t)).drop i)) =
      ∑ _t ∈ range (m+1-i), f (Y.take i) (x::Y.drop i) := by
    apply sum_congr rfl
    intro t ht
    obtain ⟨hl,hr⟩ := outside x Y i (i+t) (by omega) (by have := mem_range.mp ht; omega)
    rw [hl]
    exact hf _ _ _ _ (List.Perm.refl _) hr
  rw [h₁,h₂]
  simp [nsmul_eq_mul]

private theorem step_sum (f : List ℕ → List ℕ → ℚ) (hf : Sym f)
    (x : ℕ) (Y : List ℕ) (m : ℕ) (hm : Y.length = m) :
    (∑ t ∈ range (m+1), prefixEval f (m+1) (place x Y t)) =
    ((m+1 : ℕ) : ℚ) * prefixEval (fun U V => f (x::U) V + f U (x::V)) m Y := by
  unfold prefixEval
  rw [sum_comm]
  simp only [← Finset.mul_sum]
  calc
    _ = ∑ i ∈ range (m+1+1), ((m+1).choose i : ℚ) *
        ((i : ℚ) * f (x::Y.take (i-1)) (Y.drop (i-1)) +
         ((m+1-i : ℕ) : ℚ) * f (Y.take i) (x::Y.drop i)) := by
      apply sum_congr rfl
      intro i hi
      rw [split_places f hf x Y m i hm (by have := mem_range.mp hi; omega)]
    _ = _ := by
      simp only [mul_add,sum_add_distrib]
      conv => lhs; lhs; rw [sum_range_succ']
      conv => lhs; rhs; rw [sum_range_succ]
      simp only [Nat.cast_zero, zero_mul, mul_zero, Nat.sub_self, add_zero, Nat.add_sub_cancel]
      congr 1
      · rw [Finset.mul_sum]
        apply sum_congr rfl
        intro i _
        rw [← mul_assoc, ← Nat.cast_mul, ← Nat.succ_mul_choose_eq, Nat.cast_mul,mul_assoc]
      · rw [Finset.mul_sum]
        apply sum_congr rfl
        intro i _
        rw [← mul_assoc, ← Nat.cast_mul, ← Nat.choose_mul_succ_eq, Nat.mul_comm, Nat.cast_mul,mul_assoc]

private theorem cuts_average_aux (Y : List ℕ) (f : List ℕ → List ℕ → ℚ)
    (R : ℚ) (hf : Sym f) (h : ∀ Z : List ℕ, Z.Perm Y → prefixEval f Y.length Z < R) :
    splitEval f Y < R := by
  induction Y generalizing f with
  | nil =>
    have h₀ := h [] (List.Perm.refl _)
    simpa [splitEval, cuts, prefixEval] using h₀
  | cons x Y ih =>
    let g := fun a b => f (x::a) b + f a (x::b)
    have hg : Sym g := by
      intro a b c d hl hr
      exact congrArg₂ (· + ·) (hf _ _ _ _ (hl.cons x) hr) (hf _ _ _ _ hl (hr.cons x))
    have he : splitEval f (x::Y) = splitEval g Y := by
      simp [splitEval,cuts,g,Function.comp_def,List.sum_map_add]
    rw [he]
    apply ih g hg
    intro Z hZ
    have hn : (range (Y.length + 1)).Nonempty := ⟨0,mem_range.mpr (Nat.succ_pos Y.length)⟩
    have ht (t : ℕ) (_ : t ∈ range (Y.length+1)) : prefixEval f (Y.length+1) (place x Z t) < R :=
      h _ ((place_perm x Z t).trans (hZ.cons x))
    have hs := Finset.sum_lt_sum_of_nonempty hn ht
    rw [step_sum f hf x Z Y.length hZ.length_eq,Finset.sum_const, card_range,nsmul_eq_mul] at hs
    exact lt_of_mul_lt_mul_left hs (by positivity)

theorem split_append (X Y : List ℕ) (f : List ℕ → List ℕ → ℚ) :
    splitEval f (X ++ Y) = splitEval (fun U V =>
      ((cuts X).map (fun q => f (q.1 ++ U) (q.2 ++ V))).sum) Y := by
  induction X generalizing f with
  | nil => simp [cuts]
  | cons x X ih =>
    have he (l : List ℕ) : splitEval f (x :: l) =
        splitEval (fun a b => f (x::a) b + f a (x::b)) l := by
      simp [splitEval,cuts,Function.comp_def,List.sum_map_add]
    rw [List.cons_append, he, ih]
    simp [cuts,Function.comp_def,List.sum_map_add]

theorem cuts_average (X Y : List ℕ) (f : List ℕ → List ℕ → ℚ) (R : ℚ)
    (hf : ∀ (a b c d : List ℕ), a.Perm b → c.Perm d → f a c = f b d)
    (h : ∀ Y' : List ℕ, Y'.Perm Y →
       (∑ i ∈ Finset.range (Y.length+1), (Y.length.choose i : ℚ) *
        ((cuts X).map (fun q => f (q.1 ++ Y'.take i) (q.2 ++ Y'.drop i))).sum) < R) :
    ((cuts (X ++ Y)).map (fun p => f p.1 p.2)).sum < R := by
  change splitEval f (X++Y) < R
  rw [split_append]
  refine cuts_average_aux _ _ _ ?_ h
  intro a b c d hl hr
  apply congrArg List.sum
  apply List.map_congr_left
  intro q _
  exact hf _ _ _ _ (hl.append_left _) (hr.append_left _)

theorem loss_perm (b r : ℕ) (a a' c c' : List ℕ)
    (ha : a.Perm a') (hc : c.Perm c') : loss b r a c = loss b r a' c' := by
  simp only [loss, A, ha.sum_eq,ha.length_eq,hc.length_eq,
    (ha.map recip).sum_eq,(hc.map recip).sum_eq]

theorem cuts_average_loss (X Y : List ℕ) (b r : ℕ) (R : ℚ)
    (h : ∀ Y' : List ℕ, Y'.Perm Y →
       (∑ i ∈ Finset.range (Y.length+1), (Y.length.choose i : ℚ) *
        ((cuts X).map (fun q => loss b r (q.1 ++ Y'.take i) (q.2 ++ Y'.drop i))).sum) < R) :
    totalLoss b r (X ++ Y) < R := cuts_average X Y _ R (loss_perm b r) h

theorem reward_perm (r : ℕ) {p q : List ℕ} (hp : p.Perm q) : reward r p = reward r q := by
  simp only [reward,A,hp.length_eq,(hp.map recip).sum_eq,hp.count_eq]

theorem splitEval_perm {X Y : List ℕ} (hp : X.Perm Y)
    (f : List ℕ → List ℕ → ℚ) (hf : Sym f) : splitEval f X = splitEval f Y := by
  have step (x : ℕ) (Z : List ℕ) (g : List ℕ → List ℕ → ℚ) :
      splitEval g (x::Z) = splitEval (fun a b => g (x::a) b + g a (x::b)) Z := by
    simp [splitEval,cuts,Function.comp_def,List.sum_map_add]
  induction hp generalizing f with
  | nil => rfl
  | cons x hp ih =>
    rw [step,step x _ f]
    apply ih
    intro a b c d hl hr
    exact congrArg₂ (· + ·) (hf _ _ _ _ (hl.cons x) hr) (hf _ _ _ _ hl (hr.cons x))
  | swap x y l =>
    rw [step,step x _ f,step,step y _ (fun a b => f (x::a) b + f a (x::b))]
    unfold splitEval
    apply congrArg List.sum
    apply List.map_congr_left
    intro q _
    dsimp only
    rw [hf _ _ _ _ (List.Perm.swap x y q.1) (List.Perm.refl q.2),
        hf _ _ _ _ (List.Perm.refl q.1) (List.Perm.swap x y q.2)]
    ring
  | trans _ _ ih ji => exact (ih f hf).trans (ji f hf)

theorem totalLoss_perm (b r : ℕ) {p q : List ℕ} (hp : p.Perm q) :
    totalLoss b r p = totalLoss b r q := splitEval_perm hp _ (loss_perm b r)

theorem cuts_perm {X : List ℕ} {q : List ℕ × List ℕ} (h : q ∈ cuts X) :
    (q.1 ++ q.2).Perm X := by
  induction X generalizing q with
  | nil =>
    obtain rfl := List.mem_singleton.mp h
    exact List.Perm.refl _
  | cons x X ih =>
    rw [cuts] at h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
      exact (ih hq).cons x
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
      exact List.perm_middle.trans ((ih hq).cons x)

end G45
