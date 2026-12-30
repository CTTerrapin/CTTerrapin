import ShortExec.Short
import NewSpider.Full

/-!
# Verified hypergeometric terminal calculation

The parity count in a labelled k-subset is hypergeometric. We prove
the counting identity by adjoining labels one at a time, using Pascal's
identity. The half-table potential values are then maximized only over
the excess units, never over the parity count itself.
-/
namespace NewSpider.Short
open G45 DP Full

private def atom (σ : ℕ → ℕ) (i j : ℕ) (U : List ℕ) : ℕ :=
  if bits σ U = i ∧ U.length - bits σ U = j then 1 else 0

private theorem counts (σ : ℕ → ℕ) (M : List ℕ) (i j : ℕ) :
    ((cuts M).map (fun p => atom σ i j p.1)).sum =
      (bits σ M).choose i * (M.length - bits σ M).choose j := by
  induction M generalizing i j with
  | nil => cases i <;> cases j <;> simp [atom,bits,ex,cuts]
  | cons a M ih =>
    have hb (U : List ℕ) : bits σ (a::U) = σ a % 2 + bits σ U := rfl
    simp only [cuts,List.map_append,List.sum_append,List.map_map,Function.comp_def,ih]
    rcases (show σ a % 2 = 0 ∨ σ a % 2 = 1 by omega) with ha|ha
    · have ha' (U : List ℕ) : bits σ (a::U) = bits σ U := by rw [hb,ha,zero_add]
      have hl (U : List ℕ) : (a::U).length - bits σ (a::U) = U.length - bits σ U + 1 := by
        rw [ha',List.length_cons]; have := bits_le σ U; omega
      rw [hl,ha']
      cases j with
      | zero =>
        have hz (U : List ℕ) : atom σ i 0 (a::U) = 0 := by rw [atom,hl,if_neg (by omega)]
        simp [hz]
      | succ j =>
        have he (U : List ℕ) : atom σ i (j+1) (a::U) = atom σ i j U := by
          rw [atom,hl,ha']; simp only [Nat.succ.injEq,atom]
        simp only [he,ih,Nat.choose_succ_succ',Nat.mul_add]
    · have ha' (U : List ℕ) : bits σ (a::U) = bits σ U + 1 := by rw [hb,ha,add_comm]
      have hl (U : List ℕ) : (a::U).length - bits σ (a::U) = U.length - bits σ U := by
        rw [ha',List.length_cons,Nat.add_sub_add_right]
      rw [hl,ha']
      cases i with
      | zero =>
        have hz (U : List ℕ) : atom σ 0 j (a::U) = 0 := by simp [atom,ha']
        simp [hz]
      | succ i =>
        have he (U : List ℕ) : atom σ (i+1) j (a::U) = atom σ i j U := by
          rw [atom,hl,ha']; simp only [Nat.succ.injEq,atom]
        simp only [he,ih,Nat.choose_succ_succ',Nat.add_mul]

private theorem exchange {α β : Type} (X : List α) (Y : List β) (f : α → β → ℕ) :
    (X.map (fun x => (Y.map (fun y => f x y)).sum)).sum =
    (Y.map (fun y => (X.map (fun x => f x y)).sum)).sum := by
  induction X with
  | nil => simp
  | cons x X ih =>
    simp only [List.map_cons,List.sum_cons,List.sum_map_add,ih]

private theorem range_sum (n : ℕ) (g : ℕ → ℕ) :
    ((List.range n).map g).sum = ∑ i ∈ Finset.range n, g i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,List.sum_append,Finset.sum_range_succ,ih]

private theorem select (σ : ℕ → ℕ) (k : ℕ) (g : ℕ → ℕ) (U : List ℕ) :
    ((List.range (k+1)).map (fun i => atom σ i (k-i) U * g i)).sum =
      if U.length=k then g (bits σ U) else 0 := by
  have ht := bits_le σ U
  rw [range_sum]
  by_cases hu : U.length=k
  · rw [if_pos hu,Finset.sum_eq_single_of_mem (bits σ U) (Finset.mem_range.mpr (by omega))]
    · simp [atom,hu]
    · intro i _ hi
      simp [atom,Ne.symm hi]
  · rw [if_neg hu]
    apply Finset.sum_eq_zero
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [atom,if_neg (by omega),zero_mul]

theorem hypergeometric (σ : ℕ → ℕ) (M : List ℕ) (k : ℕ) (g : ℕ → ℕ) :
    ((cuts M).map (fun p => if p.1.length=k then g (bits σ p.1) else 0)).sum =
    ((List.range (k+1)).map (fun i =>
      (bits σ M).choose i * (M.length-bits σ M).choose (k-i) * g i)).sum := by
  have he := exchange (cuts M) (List.range (k+1))
    (fun p i => atom σ i (k-i) p.1 * g i)
  simp only [select σ k g, List.sum_map_mul_right,counts] at he
  exact he

theorem total_mass (σ : ℕ → ℕ) (M : List ℕ) (k B : ℕ) (a b : Layer) :
    mass M (fun U _ => if U.length = k then (top a b (bits σ M) B (bits σ U):ℚ) else 0) =
      (total Nat.choose a b M.length k (bits σ M) B : ℚ) / M.length.choose k := by
  let g := top a b (bits σ M) B
  have he : total Nat.choose a b M.length k (bits σ M) B =
      ((cuts M).map (fun p => if p.1.length=k then g (bits σ p.1) else 0)).sum := by
    rw [hypergeometric]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    dsimp only
    split
    · rename_i h
      rw [h,zero_mul]
    · rfl
  rw [he,Nat.cast_list_sum,div_eq_mul_inv,← List.sum_map_mul_right,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  by_cases h : p.1.length = k <;> simp [h,g,div_eq_mul_inv]

private theorem fold_le (g : ℕ → ℕ) (xs : List ℕ) (s t : ℕ) (h : t ∈ xs ∨ g t ≤ s) :
    g t ≤ xs.foldl (fun mx x => max mx (g x)) s := by
  induction xs generalizing s with
  | nil => simpa using h
  | cons x xs ih =>
    rw [List.foldl_cons]
    apply ih
    rcases h with h|h
    · rcases List.mem_cons.mp h with rfl|h
      · exact Or.inr (le_max_right _ _)
      · exact Or.inl h
    · exact Or.inr (h.trans (le_max_left _ _))

theorem best_le (a b : Row) (B t : ℕ) (ht : t ≤ B) :
    get a t + get b (B-t) ≤ best a b B := by
  exact fold_le (fun x => get a x + get b (B-x)) (List.range (B+1)) 0 t
    (Or.inl (List.mem_range.mpr (by omega)))

theorem layers_eq (R : Reward) (start m E : ℕ) :
    layers R start m E = (Full.run R start E ((m+1)/2),Full.run R start E (m/2)) := by
  unfold layers
  dsimp only
  split
  · rename_i h
    rw [h]
  · rename_i h
    rw [show (m+1)/2=m/2+1 by omega,Full.run.eq_2]

private theorem finish (σ : ℕ → ℕ) (M U V : List ℕ) (R : Reward) (start m E : ℕ)
    (hm : M.length = m) (hp : (U++V).Perm M) (hu : U.length = (m+1)/2) :
    Full.potential σ R start E U + Full.potential σ R start E V ≤
      (top (layers R start m E).1 (layers R start m E).2 (bits σ M) (units σ M)
         (bits σ U) : ℚ) := by
  have hv := hp.length_eq
  rw [List.length_append] at hv
  have h₁ : bits σ U + bits σ V = bits σ M := ex_split hp (fun x => σ x%2)
  have h₂ : units σ U + units σ V = units σ M := ex_split hp (fun x => σ x/2)
  simp only [Full.potential,Full.value,top,hu,show V.length=m/2 by omega,layers_eq]
  rw [show bits σ V = bits σ M - bits σ U by omega,
    show units σ V = units σ M - units σ U by omega,← Nat.cast_add]
  exact Nat.cast_le.mpr (best_le _ _ _ _ (by omega))

private theorem paired (M : List ℕ) (f : List ℕ → List ℕ → ℚ) (P : Potential)
    (g : List ℕ → ℚ) (m : ℕ) (hm : M.length=m)
    (sym : ∀ U V, (U++V).Perm M → f U V = f V U)
    (step : ∀ U V, (U,V) ∈ cuts M → half m U.length (f U V) + prior P U ≤ P U)
    (last : ∀ U V, (U++V).Perm M → U.length=(m+1)/2 → P U + P V ≤ g U) :
    mass M f ≤ mass M (fun U _ => if U.length=(m+1)/2 then g U else 0) := by
  let k := (m+1)/2
  let l := m/2
  have hkl : k+l = m := by dsimp [k,l]; omega
  let t := fun U V : List ℕ => half m U.length (f U V)
  have h₁ := telescope M k (by omega) t P (fun U V h _ => step U V h)
  have h₂ := telescope M l (by omega) t P (fun U V h _ => step U V h)
  rw [mass_symm M (fun U V => if U.length ≤ l then t U V else 0),
    mass_symm M (fun U _ => if U.length = l then P U else 0)] at h₂
  have he : mass M f = mass M (fun U V => if U.length ≤ k then t U V else 0) +
      mass M (fun U V => if V.length ≤ l then t V U else 0) := by
    rw [← mass_add]
    apply mass_congr
    intro U V h
    have hp : (U++V).Perm M := cuts_perm h
    have ht := hp.length_eq
    rw [List.length_append] at ht
    dsimp only [t,k,l,half]
    rw [← sym U V hp]
    split_ifs <;> first | omega | ring1
  rw [he]
  refine (add_le_add h₁ h₂).trans ?_
  rw [← mass_add]
  apply mass_le
  intro U V h
  have hp : (U++V).Perm M := cuts_perm h
  have ht := hp.length_eq
  rw [List.length_append] at ht
  by_cases he : U.length = k
  · rw [if_pos he,if_pos (show V.length = l by omega), if_pos he]
    exact last _ _ hp he
  · rw [if_neg he,if_neg (show V.length ≠ l by omega), if_neg he,add_zero]

private theorem step_le {R : Reward} {start m E : ℕ} (σ : ℕ → ℕ) (M : List ℕ)
    (he : ex σ M = E) (f : List ℕ → List ℕ → ℚ)
    (early : ∀ U V, (U++V).Perm M → U.length < start → f U V = 0)
    (row : ∀ U V, (U++V).Perm M → start ≤ U.length →
      half m U.length (f U V) ≤ (get (R U.length) (ex σ U):ℚ))
    (U V : List ℕ) (hc : (U,V) ∈ cuts M) :
    half m U.length (f U V) + prior (Full.potential σ R start E) U ≤
      Full.potential σ R start E U := by
  have hp : (U++V).Perm M := cuts_perm hc
  have ht := ex_split hp σ
  have hue : ex σ U ≤ E := by omega
  by_cases hu : U.length < start
  · rw [early U V hp hu,Full.prior_zero σ R U hu.le,Full.potential,Full.value]
    simp [half]
  · have hsplit := split_ex σ U
    refine (add_le_add (row U V hp (by omega)) (Full.prior_bound σ R start E U hue)).trans ?_
    rw [Full.potential,Full.value,Full.run_value R (by omega) (bits_le σ U) (by omega),
      Nat.cast_add,hsplit]

theorem verify_sound {R : Reward} {start m E cap : ℕ} {fallback : ℕ → Bool}
    (σ : ℕ → ℕ) (M : List ℕ) (hm : M.length=m) (he : ex σ M = E)
    (f : List ℕ → List ℕ → ℚ)
    (sym : ∀ U V, (U++V).Perm M → f U V = f V U)
    (early : ∀ U V, (U++V).Perm M → U.length < start → f U V=0)
    (row : ∀ U V, (U++V).Perm M → start ≤ U.length →
      half m U.length (f U V) ≤ (get (R U.length) (ex σ U) : ℚ))
    (hs : verify Nat.choose R start m E cap fallback = true)
    (hfallback : fallback (ex (fun x=>σ x%2) M) = true → mass M f ≤ (cap:ℚ)) :
    mass M f ≤ (cap:ℚ) := by
  have hb := bits_le σ M
  have ht := (split_ex σ M).trans he
  have hh := List.all_eq_true.mp hs (bits σ M) (List.mem_range.mpr (by omega))
  have hu : (E-bits σ M)/2 = units σ M := by omega
  simp only [hu,ht,bne_self_eq_false,Bool.false_or,Bool.or_eq_true,decide_eq_true_eq] at hh
  rcases hh with hh|hh
  · refine le_trans (paired M f (Full.potential σ R start E)
      (fun U => (top (layers R start m E).1 (layers R start m E).2 (bits σ M)
        (units σ M) (bits σ U) : ℚ)) m hm sym (step_le σ M he f early row)
        (fun U V hp hu' => finish σ M U V R start m E hm hp hu')) ?_
    rw [total_mass,hm]
    have hpos : (0:ℚ) < m.choose ((m+1)/2) :=
      by exact_mod_cast Nat.choose_pos (show (m+1)/2 ≤ m by omega)
    rw [div_le_iff₀ hpos,mul_comm]
    exact_mod_cast hh
  · exact hfallback hh

end NewSpider.Short
