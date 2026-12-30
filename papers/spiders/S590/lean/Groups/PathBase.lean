import Groups.Defs

namespace G45

theorem H_pos (M : List ℕ) (hs : ∀ d ∈ M, 2 ≤ d) : 0 < H M := by
  have hf : (0:ℚ) < M.length.factorial := by exact_mod_cast Nat.factorial_pos _
  apply mul_pos hf
  clear hf
  induction M with
  | nil => simp
  | cons a M ih =>
    rw [List.map_cons,List.prod_cons]
    apply mul_pos _ (ih fun d h => hs d (List.mem_cons_of_mem _ h))
    exact sub_pos.mpr (by exact_mod_cast (hs a List.mem_cons_self))

end G45

namespace G45

/-- There is exactly one labelled selection with empty left list. -/
theorem cut_empty (M : List ℕ) (f : List ℕ → ℚ) :
    ((cuts M).map (fun q => if q.1.length = 0 then f q.2 else 0)).sum = f M := by
  induction M generalizing f with
  | nil => simp [cuts]
  | cons a M ih =>
    simp only [cuts,List.map_append,List.sum_append,List.map_map,Function.comp_def,
      List.length_cons,Nat.succ_ne_zero,ite_false,List.map_const',List.sum_replicate,
      nsmul_eq_mul,mul_zero,zero_add]
    exact ih (fun q => f (a::q))

def pick (M : List ℕ) (f : ℕ → List ℕ → ℚ) :=
    ((cuts M).map (fun q => if q.1.length = 1 then f q.1.sum q.2 else 0)).sum

theorem pick_cons (d : ℕ) (M : List ℕ) (f : ℕ → List ℕ → ℚ) :
    pick (d::M) f = f d M + pick M (fun a q => f a (d::q)) := by
  simp only [pick,cuts,List.map_append,List.sum_append,List.map_map,Function.comp_def,
    List.length_cons,Nat.succ.injEq,List.sum_cons]
  congr 1
  rw [← cut_empty M (fun q => f d q)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro q _
  dsimp only
  split
  · next h => simp [List.length_eq_zero_iff.mp h]
  · rfl

/-- A sum over singleton labelled selections reduces to one summand per label,
including repeated values. -/
theorem pick_eq (M : List ℕ) (f : ℕ → List ℕ → ℚ) (g : ℕ → ℚ)
    (he : ∀ d q, (d::q).Perm M → f d q = g d) :
    pick M f = (M.map g).sum := by
  induction M generalizing f with
  | nil => simp [pick,cuts]
  | cons a M ih =>
    rw [pick_cons,he a M (List.Perm.refl _),List.map_cons,List.sum_cons]
    congr 1
    apply ih
    intro d q h
    exact he d _ ((List.Perm.swap a d q).trans (h.cons a))

end G45
