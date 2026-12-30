import NewSpider.TwoCuts

/-!
# Bounding the sum over all cut levels by a potential
Uniform deletion transports the normalized subset measure at one level
to its predecessor. We can therefore add inequalities over all levels,
leaving only the boundary term. Reversing the other half yields a
bound that couples complementary excesses at the middle level.
-/
namespace NewSpider
open G45
abbrev Potential := List ℕ → ℚ

def prior (P : Potential) (U : List ℕ) : ℚ :=
  pick U (fun _ L => P L) / U.length

private theorem prior_term (M U V : List ℕ) (h : (U,V) ∈ cuts M) (P : Potential) :
    (M.length : ℚ) * (prior P U / (M.length.choose U.length : ℚ)) =
    pick U (fun _ X => P X / ((M.length-1).choose X.length : ℚ)) := by
  have hlen : (U ++ V).length = M.length := (cuts_perm h).length_eq
  rw [List.length_append] at hlen
  cases U with
  | nil => simp [prior,pick,cuts]
  | cons d U =>
    rw [List.length_cons] at hlen
    have he : (M.length:ℚ) * ((M.length-1).choose U.length:ℚ) =
        (M.length.choose (U.length+1) : ℚ) * ((U.length+1:ℕ):ℚ) := by
      have hh := Nat.succ_mul_choose_eq (M.length-1) U.length
      rw [show (M.length-1).succ = M.length by omega] at hh
      exact_mod_cast hh
    have h₁ : (0:ℚ) < ((M.length-1).choose U.length:ℚ) := by
      exact_mod_cast Nat.choose_pos (by omega : U.length ≤ M.length-1)
    have h₂ : (0:ℚ) < (M.length.choose (U.length+1) : ℚ) := by
      exact_mod_cast Nat.choose_pos (by omega : U.length+1 ≤ M.length)
    rw [pick_congr _ _ (fun _ X => P X * (1 / ((M.length-1).choose U.length:ℚ))) (by
      intro a X hp
      have hh := hp.length_eq
      simp only [List.length_cons,Nat.succ.injEq] at hh
      simp [hh,div_eq_mul_inv]),pick_mul_right,prior,List.length_cons]
    rw [Nat.cast_add,Nat.cast_one] at he ⊢
    field_simp
    rw [mul_right_comm (M.length:ℚ),he]; ring

theorem mass_prior (M : List ℕ) (P : Potential) :
    mass M (fun U _ => prior P U) = mass M (fun U V => if V = [] then 0 else P U) := by
  by_cases hM : M = []
  · simp [hM,mass_zero,prior]
  have hn : (M.length:ℚ) ≠ 0 := by exact_mod_cast (List.length_pos_of_ne_nil hM).ne'
  apply mul_left_cancel₀ hn
  rw [mass_symm M (fun U V => if V = [] then 0 else P U),mass_step M (fun U V => if U = [] then 0 else P V)
    (by simp) (by intro U V W hp; simp only [← List.length_eq_zero_iff,hp.length_eq])]
  simp only [List.cons_ne_nil,if_false]
  let g (L : List ℕ) := ((cuts L).map fun q => P q.1 /
    ((M.length-1).choose q.1.length : ℚ)).sum
  rw [pick_congr _ _ (fun _ L => g L) (by
    intro d L hp
    have hh := hp.length_eq
    rw [List.length_cons] at hh
    rw [mass_symm]
    unfold g mass
    rw [← hh,Nat.add_sub_cancel])]
  unfold g mass
  rw [pick_cut M (fun _ X _ => P X / ((M.length-1).choose X.length:ℚ)),
    ← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  exact fun _ h => prior_term M _ _ h P

private theorem layer_sum (M : List ℕ) (k : ℕ) (c : ℚ) :
    ((cuts M).map fun q => if q.1.length = k then c else 0).sum =
       (M.length.choose k : ℚ) * c := by
  induction M generalizing k with
  | nil => cases k <;> simp [cuts]
  | cons d M ih =>
    cases k with
    | zero =>
      simpa using (cut_empty (d::M) (fun _ => c))
    | succ k =>
      simp only [cuts,List.map_append,List.sum_append,List.map_map,Function.comp_def,
        List.length_cons,Nat.succ.injEq,ih,Nat.choose,Nat.cast_add,add_mul]

theorem mass_layer (M : List ℕ) (k : ℕ) (hk : k ≤ M.length) (c : ℚ) :
    mass M (fun U _ => if U.length = k then c else 0) = c := by
  have hc : (0:ℚ) < M.length.choose k := by exact_mod_cast Nat.choose_pos hk
  rw [mass]
  conv => rhs; rw [← mul_div_cancel₀ c hc.ne',← layer_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro q _
  by_cases h : q.1.length = k <;> simp [h]

/-- A potential only has to be valid through level k. -/
theorem telescope (M : List ℕ) (k : ℕ) (hk : k ≤ M.length)
    (f : List ℕ → List ℕ → ℚ) (P : Potential)
    (step : ∀ U V, (U,V) ∈ cuts M → U.length ≤ k → f U V + prior P U ≤ P U) :
    mass M (fun U V => if U.length ≤ k then f U V else 0) ≤
    mass M (fun U _ => if U.length = k then P U else 0) := by
  let B : Potential := fun U => if U.length < k then P U else 0
  apply le_of_add_le_add_right (a := mass M (fun U _ => prior B U))
  conv => rhs; rhs; rw [mass_prior]
  rw [← mass_add,← mass_add]
  apply mass_le
  intro U V hc
  have hL : (U++V).length = M.length := (cuts_perm hc).length_eq
  rw [List.length_append] at hL
  by_cases hl : U.length ≤ k
  · have he : prior B U = prior P U := by
      unfold prior
      rw [pick_congr _ _ (fun _ L => P L) (by
        intro d L hp
        have hh := hp.length_eq
        rw [List.length_cons] at hh
        exact if_pos (by omega : L.length < k))]
    rw [he,if_pos hl]
    refine (step U V hc hl).trans ?_
    by_cases h : U.length = k
    · simp [B,h]
    · have hn : V ≠ [] := by rintro rfl; simp at hL; omega
      simp [B,h,hn,show U.length < k by omega]
  · have he : prior B U = 0 := by
      unfold prior
      rw [pick_congr _ _ (fun _ _ => 0) (by
        intro d L hp
        have hh := hp.length_eq
        rw [List.length_cons] at hh
        exact if_neg (by omega : ¬ L.length < k)),pick_const,mul_zero,zero_div]
    simp [B,hl,he,show U.length ≠ k by omega,show ¬ U.length < k by omega]

/-- The middle row is shared equally when the number of labels is even. -/
def half (n j : ℕ) (x : ℚ) : ℚ :=
  if 2*j < n then x else if 2*j = n then x/2 else 0

theorem combine (M : List ℕ) (k l : ℕ) (hm : k+l = M.length)
    (f g : List ℕ → List ℕ → ℚ) (P : Potential) (C : ℚ)
    (ha : ∀ U V, (U++V).Perm M → f U V =
      (if U.length ≤ k then g U V else 0) + (if V.length ≤ l then g V U else 0))
    (hs : ∀ U V, (U++V).Perm M → U.length ≤ k → g U V + prior P U ≤ P U)
    (hl : l ≤ k)
    (hc : ∀ U V, (U++V).Perm M → U.length = k → P U + P V ≤ C) :
    mass M f ≤ C := by
  have h₁ := telescope M k (by omega) g P (fun U V h => hs U V (cuts_perm h))
  have h₂ := telescope M l (by omega) g P
    (fun U V h h' => hs U V (cuts_perm h) (h'.trans hl))
  rw [mass_symm M (fun U V => if U.length ≤ l then g U V else 0),
    mass_symm M (fun U _ => if U.length = l then P U else 0)] at h₂
  rw [mass_congr M f _ (fun U V h => ha U V (cuts_perm h)),mass_add]
  refine (add_le_add h₁ h₂).trans ?_
  rw [← mass_add]
  conv => rhs; rw [← mass_layer M k (by omega) C]
  apply mass_le
  intro U V h
  have hp : (U++V).Perm M := cuts_perm h
  have ht := hp.length_eq
  rw [List.length_append] at ht
  by_cases he : U.length = k
  · simpa [he,show V.length = l by omega] using hc _ _ hp he
  · simp [he,show V.length ≠ l by omega]

theorem half_bound (M : List ℕ) (f : List ℕ → List ℕ → ℚ) (P : Potential) (C : ℚ)
    (hf : ∀ U V, (U++V).Perm M → f U V = f V U)
    (hs : ∀ U V, (U++V).Perm M → U.length ≤ (M.length+1)/2 →
      half M.length U.length (f U V) + prior P U ≤ P U)
    (hc : ∀ U V, (U++V).Perm M → U.length = (M.length+1)/2 → P U + P V ≤ C) :
    mass M f ≤ C := by
  apply combine M ((M.length+1)/2) (M.length/2) (by omega) f
    (fun U V => half M.length U.length (f U V)) P C _ hs (by omega) hc
  intro U V hp
  have ht := hp.length_eq
  rw [List.length_append] at ht
  dsimp only
  rw [← hf _ _ hp]
  dsimp only [half]
  split_ifs <;> first | omega | ring1

end NewSpider
