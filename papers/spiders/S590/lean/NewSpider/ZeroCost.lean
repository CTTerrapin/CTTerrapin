import NewSpider.ZeroBase

/-!
# Elementary estimates for the normalized cost

The exact first difference shows monotonicity in both marks. On [1,2]
the coefficient of each increment is at most one. No calculus or
floating-point approximation is used.
-/
namespace NewSpider.Zero
open G45

theorem F_symm (j k : ℕ) (u v : ℚ) : F j k u v = F k j v u := by
  unfold F
  rw [mul_comm u v,add_comm ((j:ℚ)*u),add_comm (j:ℚ)]

private theorem F_diff {j k : ℕ} {u w v : ℚ} (hj : 0 < j) (hk : 0 < k)
    (hu : 0 < u) (hw : 0 < w) (hv : 0 < v) :
    F j k w v - F j k u v = (w-u) * ((k:ℚ)*(j+k)*v^2) /
      (((j:ℚ)*w+k*v)*((j:ℚ)*u+k*v)) := by
  have h₁ : (0:ℚ) < (j:ℚ)*w+k*v := by positivity
  have h₂ : (0:ℚ) < (j:ℚ)*u+k*v := by positivity
  unfold F
  field_simp
  ring

theorem F_mono_left {j k : ℕ} {u w v : ℚ} (hj : 0 < j) (hk : 0 < k)
    (hu : 0 < u) (hv : 0 < v) (huw : u ≤ w) : F j k u v ≤ F j k w v := by
  rw [← sub_nonneg,F_diff hj hk hu (lt_of_lt_of_le hu huw) hv]
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr huw) (by positivity)) (by
    have := lt_of_lt_of_le hu huw
    positivity)

theorem F_mono {j k : ℕ} {u v w x : ℚ} (hj : 0 < j) (hk : 0 < k)
    (hu : 0 < u) (hv : 0 < v) (huw : u ≤ w) (hvx : v ≤ x) :
    F j k u v ≤ F j k w x := by
  refine le_trans (F_mono_left hj hk hu hv huw) ?_
  rw [F_symm j k w v,F_symm j k w x]
  exact F_mono_left hk hj hv (lt_of_lt_of_le hu huw) hvx

private theorem F_lip {j k : ℕ} {u w v : ℚ} (hj : 0 < j) (hk : 0 < k)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hv' : v ≤ 2) (huw : u ≤ w) :
    F j k w v - F j k u v ≤ w-u := by
  have hu0 : 0 < u := by linarith
  have hv0 : 0 < v := by linarith
  have hw0 : 0 < w := by linarith
  have h₁ : (0:ℚ) < (j:ℚ)*w+k*v := by positivity
  have h₂ : (0:ℚ) < (j:ℚ)*u+k*v := by positivity
  rw [F_diff hj hk hu0 hw0 hv0, div_le_iff₀ (mul_pos h₁ h₂)]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr huw)
  have ht : (0:ℚ) ≤ (j:ℚ)*k*v*(2-v) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hv')
  calc
    _ ≤ ((j:ℚ)+k*v)*((j:ℚ)+k*v) := by
      linarith only [ht,sq_nonneg (j:ℚ)]
    _ ≤ _ := by
      have hw : 1 ≤ w := le_trans hu huw
      exact mul_le_mul (lower_term hw) (lower_term hu)
        (by positivity) h₁.le
  where
  lower_term {a : ℚ} (ha : 1 ≤ a) :
      (j:ℚ)+k*v ≤ (j:ℚ)*a+k*v := by
    exact add_le_add_right (le_mul_of_one_le_right (Nat.cast_nonneg _) ha) _

theorem F_lipschitz {j k : ℕ} {u v w x : ℚ} (hj : 0 < j) (hk : 0 < k)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hw : w ≤ 2) (hx : x ≤ 2) (huw : u ≤ w) (hvx : v ≤ x) :
    F j k w x ≤ F j k u v + (w-u) + (x-v) := by
  have h₁ := F_lip hj hk hu hv (le_trans hvx hx) huw
  have h₂ := F_lip hk hj hv (le_trans hu huw) hw hvx
  rw [F_symm k j x w,F_symm k j v w] at h₂
  linarith only [h₁,h₂]

theorem average {M U V : List ℕ} (hp : (U++V).Perm M)
    (hi : 0 < U.length) (hj : 0 < V.length) :
    A M = ((U.length:ℚ) * A U + (V.length:ℚ) * A V) / ((U.length:ℚ) + V.length) := by
  unfold A
  rw [← (hp.map recip).sum_eq,← hp.length_eq,List.length_append,
    Nat.cast_add,List.map_append,List.sum_append]
  field_simp
  ring

theorem cost_eq {M U V : List ℕ} (hp : (U++V).Perm M)
    (hi : 0 < U.length) (hj : 0 < V.length) :
    A U * A V / A M = F U.length V.length (A U) (A V) := by
  rw [average hp hi hj]
  rfl

theorem recip_lower (M : List ℕ) (hs : ∀ a ∈ M, 2 ≤ a) :
    (M.count 3 : ℚ) / 6 ≤ (M.map recip).sum := by
  induction M with
  | nil => simp
  | cons d M ih =>
    have hd : (2:ℚ) ≤ d := by exact_mod_cast hs d List.mem_cons_self
    have h₀ : (0:ℚ) < (d:ℚ)-1 := by linarith
    have hr : 0 ≤ recip d := div_nonneg zero_le_one h₀.le
    specialize ih (fun a ha => hs a (List.mem_cons_of_mem _ ha))
    rw [List.map_cons,List.sum_cons,List.count_cons]
    by_cases he : d = 3
    · subst d
      norm_num [recip] at ih ⊢
      linarith
    · simp only [beq_iff_eq,he,if_false,add_zero]
      exact ih.trans (le_add_of_nonneg_left hr)

theorem cap_bounds (I U : List ℕ) (hs : ∀ d ∈ I++U, 2 ≤ d) :
    1 ≤ capped I U ∧ capped I U ≤ A (I++U) := by
  refine ⟨?_,sub_le_self _ (div_nonneg (div_nonneg (Nat.cast_nonneg _) (by positivity)) (by norm_num))⟩
  have h₁ := recip_lower (I++U) hs
  rw [List.count_append,Nat.cast_add] at h₁
  have h₂ : (U.count 3 : ℚ) / 6 ≤ ((I++U).map recip).sum := by
    linarith only [h₁,Nat.cast_nonneg (α := ℚ) (I.count 3)]
  have h₃ := div_le_div_of_nonneg_right h₂ (Nat.cast_nonneg (α := ℚ) (I++U).length)
  rw [capped,A,List.length_append,Nat.cast_add]
  rw [List.length_append,Nat.cast_add,div_right_comm] at h₃
  linarith only [h₃]

theorem target_lengths {M U V : List ℕ} (hp : (U++V).Perm M) (hw : M.sum = 1170)
    (ht : target U.sum) : 0 < U.length ∧ 0 < V.length := by
  have he := hp.sum_eq
  rw [List.sum_append] at he
  unfold target at ht
  constructor
  · by_contra! h
    have hz : U = [] := List.length_eq_zero_iff.mp (by omega)
    simp [hz] at ht
  · by_contra! h
    have hz : V = [] := List.length_eq_zero_iff.mp (by omega)
    rw [hz,List.sum_nil] at he
    omega

end NewSpider.Zero
