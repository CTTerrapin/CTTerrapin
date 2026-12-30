import Groups.Average
import Groups.PathBase

/-!
# Prefix mass and deletion of a label

A uniformly permuted list has probability 1 / choose(n,k) for each
labelled k-subset as its prefix. Double counting a distinguished label
in that subset proves the deletion rules below, including the case
of repeated part sizes. The sums include the empty and full prefixes.
-/
namespace NewSpider
open G45

def mass (M : List ℕ) (f : List ℕ → List ℕ → ℚ) : ℚ :=
  ((cuts M).map (fun q => f q.1 q.2 / (M.length.choose q.1.length : ℚ))).sum

theorem mass_zero (f : List ℕ → List ℕ → ℚ) : mass [] f = f [] [] := by
  simp [mass, cuts]

theorem mass_add (M : List ℕ) (f g : List ℕ → List ℕ → ℚ) :
    mass M (fun U V => f U V + g U V) = mass M f + mass M g := by
  simp only [mass,add_div,List.sum_map_add]

theorem mass_congr (M : List ℕ) (f g : List ℕ → List ℕ → ℚ)
    (h : ∀ U V, (U,V) ∈ cuts M → f U V = g U V) : mass M f = mass M g := by
  unfold mass
  apply congrArg List.sum
  apply List.map_congr_left
  intro q hq
  rw [h _ _ hq]

theorem mass_le (M : List ℕ) (f g : List ℕ → List ℕ → ℚ)
    (h : ∀ U V, (U,V) ∈ cuts M → f U V ≤ g U V) : mass M f ≤ mass M g := by
  apply List.sum_le_sum
  intro q hq
  exact div_le_div_of_nonneg_right (h _ _ hq) (by positivity)

theorem pick_le (M : List ℕ) (f g : ℕ → List ℕ → ℚ)
    (h : ∀ d L, (d::L).Perm M → f d L ≤ g d L) : pick M f ≤ pick M g := by
  induction M generalizing f g with
  | nil => simp [pick, cuts]
  | cons a M ih =>
    rw [pick_cons, pick_cons]
    apply add_le_add (h a M (List.Perm.refl _))
    apply ih
    intro d L hp
    exact h _ _ ((List.Perm.swap a d L).trans (hp.cons a))

theorem pick_congr (M : List ℕ) (f g : ℕ → List ℕ → ℚ)
    (h : ∀ d L, (d::L).Perm M → f d L = g d L) : pick M f = pick M g :=
  le_antisymm (pick_le M f g (fun d L hp => (h d L hp).le))
    (pick_le M g f (fun d L hp => (h d L hp).ge))

theorem pick_const (M : List ℕ) (c : ℚ) :
    pick M (fun _ _ => c) = (M.length : ℚ) * c := by
  rw [pick_eq M _ (fun _ => c) (by intros; rfl),
    List.map_const', List.sum_replicate, nsmul_eq_mul]

theorem pick_add (M : List ℕ) (f g : ℕ → List ℕ → ℚ) :
    pick M (fun d L => f d L + g d L) = pick M f + pick M g := by
  induction M generalizing f g with
  | nil => simp [pick,cuts]
  | cons a M ih =>
    rw [pick_cons, pick_cons a M f, pick_cons a M g,
      ih (fun d L => f d (a::L)) (fun d L => g d (a::L))]
    ring

theorem pick_mul_right (M : List ℕ) (f : ℕ → List ℕ → ℚ) (x : ℚ) :
    pick M (fun d L => f d L * x) = pick M f * x := by
  induction M generalizing f with
  | nil => simp [pick,cuts]
  | cons a M ih => rw [pick_cons,pick_cons,ih (fun d L => f d (a::L)), add_mul]

theorem map_count (M : List ℕ) (d : ℕ) :
    (M.map fun a => if a = d then (1:ℚ) else 0).sum = (M.count d : ℚ) := by
  induction M with
  | nil => simp
  | cons a M ih => by_cases h : a = d <;> simp [List.count_cons,h,ih,add_comm]

theorem pick_count (M : List ℕ) (d : ℕ) :
    pick M (fun x _ => if x = d then 1 else 0) = (M.count d : ℚ) := by
  rw [pick_eq M _ (fun x => if x = d then 1 else 0) (by intros; rfl),map_count]

theorem pick_cut (M : List ℕ) (f : ℕ → List ℕ → List ℕ → ℚ) :
    pick M (fun d L => ((cuts L).map (fun q => f d q.1 q.2)).sum) =
    ((cuts M).map (fun q => pick q.1 (fun d X => f d X q.2))).sum := by
  induction M generalizing f with
  | nil => simp [pick,cuts]
  | cons a M ih =>
    rw [pick_cons]
    simp only [cuts,List.map_append,List.sum_append,List.map_map,Function.comp_def,
      pick_cons, List.sum_map_add]
    rw [pick_add M
      (fun d L => ((cuts L).map fun q => f d (a::q.1) q.2).sum)
      (fun d L => ((cuts L).map fun q => f d q.1 (a::q.2)).sum),
      ih (fun d X Y => f d (a::X) Y), ih (fun d X Y => f d X (a::Y) ), add_assoc]

theorem cuts_swap (M : List ℕ) (f : List ℕ → List ℕ → ℚ) :
    ((cuts M).map (fun q => f q.1 q.2)).sum = ((cuts M).map (fun q => f q.2 q.1)).sum := by
  induction M generalizing f with
  | nil => rfl
  | cons a M ih =>
    simp only [cuts,List.map_append,List.sum_append,List.map_map,Function.comp_def]
    rw [ih (fun U V => f (a::U) V), ih (fun U V => f U (a::V)),add_comm]

theorem mass_symm (M : List ℕ) (f : List ℕ → List ℕ → ℚ) :
    mass M f = mass M (fun U V => f V U) := by
  unfold mass
  rw [cuts_swap M (fun U V => f U V / (M.length.choose U.length : ℚ))]
  apply congrArg List.sum
  apply List.map_congr_left
  intro q hq
  have hp := (cuts_perm hq).length_eq
  rw [List.length_append] at hp
  rw [Nat.choose_symm_of_eq_add hp.symm]

private theorem mark_term (M U V : List ℕ) (h : (U,V) ∈ cuts M)
    (f : List ℕ → List ℕ → ℚ) (hp : ∀ U U' V, U.Perm U' → f U V = f U' V)
    (g : ℕ → ℚ) :
    (M.length : ℚ) * (((U.map g).sum / U.length) * f U V / (M.length.choose U.length : ℚ)) =
    pick U (fun d X => g d * (f (d::X) V / ((X.length+V.length).choose X.length : ℚ))) := by
  have hlen : (U ++ V).length = M.length := (cuts_perm h).length_eq
  rw [List.length_append] at hlen
  cases U with
  | nil => simp [pick,cuts]
  | cons a U =>
    rw [List.length_cons] at hlen
    let c := f (a::U) V / ((U.length+V.length).choose U.length : ℚ)
    have hh (d : ℕ) (X : List ℕ) (hd : (d::X).Perm (a::U)) :
        g d * (f (d::X) V / ((X.length+V.length).choose X.length : ℚ)) = g d * c := by
      have hx := hd.length_eq
      simp only [List.length_cons,Nat.succ.injEq] at hx
      rw [hp _ _ _ hd,hx]
    rw [pick_congr _ _ _ hh,pick_mul_right,pick_eq _ _ g (by intros; rfl)]
    unfold c
    have hm : M.length = U.length + V.length + 1 := by omega
    have hc : (M.length : ℚ) * ((U.length+V.length).choose U.length : ℚ) =
        (M.length.choose (U.length+1) : ℚ) * ((U.length+1 : ℕ) : ℚ) := by
      rw [hm]
      exact_mod_cast Nat.succ_mul_choose_eq (U.length + V.length) U.length
    have h₁ : (0:ℚ) < ((U.length+V.length).choose U.length : ℚ) := by
      exact_mod_cast Nat.choose_pos (Nat.le_add_right _ _)
    have h₂ : (0:ℚ) < (M.length.choose (U.length+1) : ℚ) := by
      exact_mod_cast Nat.choose_pos (show U.length+1 ≤ M.length by omega)
    have h₃ : (0:ℚ) < ((U.length+1 : ℕ) : ℚ) := by positivity
    rw [List.length_cons]
    field_simp
    rw [Nat.cast_add, Nat.cast_one] at hc
    rw [mul_right_comm (M.length:ℚ), hc]
    ring

theorem mass_mark (M : List ℕ) (f : List ℕ → List ℕ → ℚ)
    (hp : ∀ U U' V, U.Perm U' → f U V = f U' V) (g : ℕ → ℚ) :
    (M.length : ℚ) * mass M (fun U V => ((U.map g).sum / U.length) * f U V) =
    pick M (fun d L => g d * mass L (fun U V => f (d::U) V)) := by
  unfold mass
  simp only [← List.sum_map_mul_left]
  rw [← show pick M (fun d L => ((cuts L).map fun q =>
        g d * (f (d::q.1) q.2 / ((q.1.length+q.2.length).choose q.1.length : ℚ))).sum) =
       pick M (fun d L => ((cuts L).map fun q =>
        g d * (f (d::q.1) q.2 / (L.length.choose q.1.length : ℚ))).sum) from by
        apply pick_congr
        intro d L _
        apply congrArg List.sum
        apply List.map_congr_left
        intro q hq
        have hh := (cuts_perm hq).length_eq
        rw [List.length_append] at hh
        rw [hh]]
  rw [pick_cut M (fun d X Y => g d * (f (d::X) Y / ((X.length+Y.length).choose X.length : ℚ)))]
  apply congrArg List.sum
  apply List.map_congr_left
  intro q hq
  exact mark_term M _ _ hq f hp g

theorem cuts_nil {M V : List ℕ} (h : ([], V) ∈ cuts M) : V = M := by
  induction M generalizing V with
  | nil => simpa [cuts] using h
  | cons a M ih =>
    rw [cuts] at h
    rcases List.mem_append.mp h with hx | hx
    · obtain ⟨_,_,hh⟩ := List.mem_map.mp hx
      simp at hh
    · obtain ⟨⟨U,W⟩,hc,hh⟩ := List.mem_map.mp hx
      simp only [Prod.mk.injEq] at hh
      obtain ⟨rfl,rfl⟩ := hh
      rw [ih hc]

theorem mass_step (M : List ℕ) (f : List ℕ → List ℕ → ℚ)
    (h : f [] M = 0) (hp : ∀ U U' V, U.Perm U' → f U V = f U' V) :
    (M.length : ℚ) * mass M f = pick M (fun d L => mass L (fun U V => f (d::U) V)) := by
  have hh := mass_mark M f hp (fun _ => 1)
  simp only [one_mul] at hh
  rw [← hh]
  apply congrArg ((M.length:ℚ) * ·)
  apply mass_congr
  intro U V hUV
  by_cases hU : U = []
  · subst U
    rw [cuts_nil hUV, h, mul_zero]
  · have hlen : (U.length : ℚ) ≠ 0 := by exact_mod_cast (List.length_pos_of_ne_nil hU).ne'
    rw [List.map_const',List.sum_replicate,nsmul_eq_mul,mul_one,div_self hlen,one_mul]

theorem mass_last (M : List ℕ) (f : List ℕ → List ℕ → ℚ)
    (hp : ∀ U V V', V.Perm V' → f U V = f U V') (d : ℕ) :
    (M.length : ℚ) * mass M (fun U V => f U V * ((V.count d : ℚ) / V.length)) =
    pick M (fun x L => if x = d then mass L (fun U V => f U (x::V)) else 0) := by
  have hh := mass_mark M (fun U V => f V U) (fun _ _ _ he => hp _ _ _ he)
    (fun x => if x = d then 1 else 0)
  simp only [map_count,ite_mul,one_mul,zero_mul] at hh
  refine Eq.trans ?_ (Eq.trans hh ?_)
  case refine_2 =>
    apply pick_congr
    intro x L _
    split
    · exact mass_symm L (fun U V => f V (x::U))
    · rfl
  rw [mass_symm]
  apply congrArg ((M.length:ℚ) * ·)
  apply mass_congr
  intro U V _
  exact mul_comm _ _

end NewSpider
