import NewSpider.TwoCuts

/-! # Interleaving two lists of labelled parts

The fixed labels X and the unknown labels Y may have repeated sizes,
including sizes shared between the lists. Every choice of a labelled
subset splits uniquely into a fixed and an unknown subset.
-/
namespace NewSpider
open G45

abbrev Cut4 := List ℕ → List ℕ → List ℕ → List ℕ → ℚ

def splitMass (X Y : List ℕ) (f : Cut4) : ℚ :=
  mass Y (fun U V => ((cuts X).map (fun q =>
    ((Y.length.choose U.length : ℚ) /
      ((X.length+Y.length).choose (q.1.length+U.length) : ℚ)) * f q.1 q.2 U V)).sum)

theorem splitMass_eq (X Y : List ℕ) (f : Cut4) :
    splitMass X Y f = ((cuts Y).map (fun p =>
      ((cuts X).map (fun q => f q.1 q.2 p.1 p.2 /
       ((X.length+Y.length).choose (q.1.length+p.1.length) : ℚ))).sum)).sum := by
  unfold splitMass mass
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  have hl := (cuts_perm hp).length_eq
  rw [List.length_append] at hl
  have hn : (Y.length.choose p.1.length : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (show p.1.length ≤ Y.length by omega)).ne'
  rw [div_eq_iff hn,← List.sum_map_mul_right]
  apply congrArg List.sum
  apply List.map_congr_left
  intro q _
  ring

theorem splitMass_le (X Y : List ℕ) (f g : Cut4)
    (h : ∀ I J U V, (I,J) ∈ cuts X → (U,V) ∈ cuts Y → f I J U V ≤ g I J U V) :
    splitMass X Y f ≤ splitMass X Y g := by
  rw [splitMass_eq,splitMass_eq]
  apply List.sum_le_sum
  intro p hp
  apply List.sum_le_sum
  intro q hq
  exact div_le_div_of_nonneg_right (h _ _ _ _ hq hp) (by positivity)

theorem splitMass_congr (X Y : List ℕ) (f g : Cut4)
    (h : ∀ I J U V, (I,J) ∈ cuts X → (U,V) ∈ cuts Y → f I J U V = g I J U V) :
    splitMass X Y f = splitMass X Y g :=
  le_antisymm (splitMass_le X Y f g (fun _ _ _ _ ha hb => (h _ _ _ _ ha hb).le))
    (splitMass_le X Y g f (fun _ _ _ _ ha hb => (h _ _ _ _ ha hb).ge))

theorem splitMass_add (X Y : List ℕ) (f g : Cut4) :
    splitMass X Y (fun I J U V => f I J U V + g I J U V) =
      splitMass X Y f + splitMass X Y g := by
  simp only [splitMass_eq,add_div,List.sum_map_add]

theorem splitMass_mul (X Y : List ℕ) (f : Cut4) (c : ℚ) :
    splitMass X Y (fun I J U V => c * f I J U V) = c * splitMass X Y f := by
  simp only [splitMass_eq,mul_div_assoc,← List.sum_map_mul_left]

theorem splitMass_symm (X Y : List ℕ) (f : Cut4) :
    splitMass X Y f = splitMass X Y (fun I J U V => f J I V U) := by
  rw [splitMass_eq,splitMass_eq]
  rw [cuts_swap Y (fun U V => ((cuts X).map (fun q => f q.1 q.2 U V /
       ((X.length+Y.length).choose (q.1.length+U.length) : ℚ))).sum)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  rw [cuts_swap X (fun I J => f I J p.2 p.1 /
       ((X.length+Y.length).choose (I.length+p.2.length) : ℚ))]
  apply congrArg List.sum
  apply List.map_congr_left
  intro q hq
  have hx := (cuts_perm hq).length_eq
  have hy := (cuts_perm hp).length_eq
  rw [List.length_append] at hx hy
  rw [Nat.choose_symm_of_eq_add (show X.length+Y.length =
    q.1.length+p.1.length+(q.2.length+p.2.length) by omega)]

theorem cuts_append (X Y : List ℕ) (f : List ℕ → List ℕ → ℚ) :
    ((cuts (X++Y)).map (fun q => f q.1 q.2)).sum =
      ((cuts Y).map (fun p =>
        ((cuts X).map (fun q => f (q.1 ++ p.1) (q.2 ++ p.2))).sum)).sum := by
  induction X generalizing f with
  | nil => simp [cuts]
  | cons a X ih =>
    simp only [List.cons_append,cuts,List.map_append,List.sum_append,List.map_map,
      Function.comp_def,List.sum_map_add]
    rw [ih (fun U V => f (a::U) V),ih (fun U V => f U (a::V))]

theorem mass_append (X Y : List ℕ) (f : List ℕ → List ℕ → ℚ) :
    mass (X++Y) f = splitMass X Y (fun I J U V => f (I++U) (J++V)) := by
  rw [mass,splitMass_eq,cuts_append X Y (fun U V =>
    f U V / ((X ++ Y).length.choose U.length : ℚ))]
  simp only [List.length_append]

theorem cut_mix {X Y I J U V : List ℕ} (hx : (I,J) ∈ cuts X) (hy : (U,V) ∈ cuts Y) :
    ((I++U) ++ (J++V)).Perm (X++Y) := by
  have h : (U++J).Perm (J++U) := List.perm_append_comm
  have hp := (h.append_left I).append_right V
  have hh : (I ++ J).Perm X := cuts_perm hx
  have hg : (U ++ V).Perm Y := cuts_perm hy
  refine List.Perm.trans ?_ (hh.append hg)
  simpa only [List.append_assoc] using hp

end NewSpider
