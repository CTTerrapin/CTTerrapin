import NewSpider.OneBase
import NewSpiderExec.Single

/-! # Reciprocal sums and fixed-point bounds in the singleton search -/
namespace NewSpider.OneSearch
open G45

theorem width_eq (xs : Blocks) : width xs = (fixed xs).length := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    change p.2 + width xs = (List.replicate p.2 p.1 ++ fixed xs).length
    simp [ih]

theorem weight_eq (xs : Blocks) : weight xs = (fixed xs).sum := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    change p.2 * p.1 + weight xs = (List.replicate p.2 p.1 ++ fixed xs).sum
    simp [ih]

theorem twos_eq (xs : Blocks) : twos xs = (fixed xs).count 2 := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    change (if p.1 = 2 then p.2 else 0) + twos xs =
      (List.replicate p.2 p.1 ++ fixed xs).count 2
    by_cases h : p.1 = 2
    · simp [h,ih]
    · simp [h,ih,Ne.symm h,List.count_replicate]

theorem min_weight (d : ℕ) (Y : List ℕ) (hy : ∀ a ∈ Y, d ≤ a) :
    d * Y.length ≤ Y.sum := by
  induction Y with
  | nil => simp
  | cons a Y ih =>
    have := ih (fun v hv => hy _ (List.mem_cons_of_mem _ hv))
    have := hy a List.mem_cons_self
    rw [List.length_cons,List.sum_cons,Nat.mul_succ]
    omega

/-- The supporting line to 1/x at x=1/t. -/
theorem tangent (Y : List ℕ) (hy : ∀ d ∈ Y, 2 ≤ d) (t : ℚ) :
    2 * t * Y.length - t^2 * ((Y.sum : ℚ) - Y.length) ≤ (Y.map recip).sum := by
  induction Y with
  | nil => simp
  | cons a Y ih =>
    have ht := ih (fun v hv => hy _ (List.mem_cons_of_mem _ hv))
    have ha : (2 : ℚ) ≤ a := by exact_mod_cast hy a List.mem_cons_self
    have h : 2*t - t^2*((a:ℚ)-1) ≤ recip a := by
      apply (le_div_iff₀ (by linarith : 0 < (a:ℚ)-1)).mpr
      nlinarith only [sq_nonneg (1-t*((a:ℚ)-1))]
    rw [List.length_cons,List.sum_cons,List.map_cons,List.sum_cons]
    rw [Nat.cast_add,Nat.cast_one,Nat.cast_add]
    linarith only [h,ht]

theorem jensen (Y : List ℕ) (hy : ∀ d ∈ Y, 2 ≤ d) :
    (Y.length:ℚ)^2 / ((Y.sum:ℚ)-Y.length) ≤ (Y.map G45.recip).sum := by
  by_cases h : Y.length = 0
  · simp [List.length_eq_zero_iff.mp h]
  have hw := min_weight 2 Y hy
  have hd : 0 < (Y.sum:ℚ)-Y.length := sub_pos.mpr (by exact_mod_cast (by omega : Y.length < Y.sum))
  refine le_trans (le_of_eq ?_) (tangent Y hy (Y.length / ((Y.sum:ℚ)-Y.length)))
  have he (a b : ℚ) (hb : b ≠ 0) :
      a^2 / b = 2 * (a/b) * a - (a/b)^2 * b := by
    field_simp
    ring
  exact he _ _ hd.ne'

theorem down (x d : ℕ) : ((x / d : ℕ) : ℚ) ≤ (x : ℚ) / d := by
  by_cases hd : d = 0
  · simp [hd]
  exact Spider6053.roundDown _ _ (Nat.pos_of_ne_zero hd)

theorem fixed_lower (xs : Blocks) (hx : ∀ a ∈ fixed xs, 2 ≤ a) :
    (lower xs : ℚ) ≤ (scale:ℚ) * ((fixed xs).map recip).sum := by
  induction xs with
  | nil => simp [fixed,lower]
  | cons p xs ih =>
    change (↑(p.2 * (scale / (p.1 - 1)) + lower xs) : ℚ) ≤
      (scale:ℚ) * ((List.replicate p.2 p.1 ++ fixed xs).map recip).sum
    change ∀ a ∈ List.replicate p.2 p.1 ++ fixed xs, 2 ≤ a at hx
    have ht := ih (fun _ h => hx _ (List.mem_append.mpr (.inr h)))
    rw [Nat.cast_add,Nat.cast_mul,List.map_append,List.sum_append,mul_add,
      List.map_replicate,List.sum_replicate,nsmul_eq_mul]
    apply add_le_add _ ht
    by_cases hz : p.2 = 0
    · simp [hz]
    have hd := hx p.1 (List.mem_append.mpr (.inl (List.mem_replicate.mpr ⟨hz,rfl⟩)))
    refine le_trans (mul_le_mul_of_nonneg_left (down scale (p.1-1)) (by positivity)) ?_
    rw [Nat.cast_sub (by omega : 1 ≤ p.1),Nat.cast_one,recip]
    exact le_of_eq (by ring)

def highMark (d : ℕ) : ℚ := if 4 ≤ d then recip d else 0

theorem fixed_upper (xs : Blocks) :
    (scale:ℚ) * ((fixed xs).map highMark).sum ≤ (upper xs : ℚ) := by
  induction xs with
  | nil => simp [fixed,upper]
  | cons p xs ih =>
    change (scale:ℚ) * ((List.replicate p.2 p.1 ++ fixed xs).map highMark).sum ≤
      (↑((if 4 ≤ p.1 then p.2 * up scale (p.1 - 1) else 0) + upper xs) : ℚ)
    rw [Nat.cast_add,List.map_append,List.sum_append,mul_add,
      List.map_replicate,List.sum_replicate,nsmul_eq_mul]
    apply add_le_add _ ih
    by_cases h : 4 ≤ p.1
    · rw [highMark,if_pos h,if_pos h,Nat.cast_mul]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (Spider6053.roundUp scale (p.1-1) (by omega)) (by positivity))
      rw [Nat.cast_sub (by omega : 1 ≤ p.1),Nat.cast_one,recip]
      exact le_of_eq (by ring)
    · simp [highMark,h]

theorem unknown_upper (d : ℕ) (Y : List ℕ) (hy : ∀ a ∈ Y, d ≤ a) :
    (scale:ℚ) * (Y.map highMark).sum ≤ (Y.length : ℚ) * up scale (max 3 (d-1)) := by
  induction Y with
  | nil => simp
  | cons a Y ih =>
    have ht := ih (fun _ h => hy _ (List.mem_cons_of_mem _ h))
    have ha := hy a List.mem_cons_self
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,
      mul_add,add_mul,one_mul,add_comm (_ * _ : ℚ) (↑(up _ _) : ℚ)]
    apply add_le_add _ ht
    by_cases h : 4 ≤ a
    · rw [highMark,if_pos h,recip,← mul_div_assoc,mul_one]
      refine le_trans ?_ (Spider6053.roundUp scale (max 3 (d-1)) (by omega))
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      rw [← Nat.cast_one (R:=ℚ),← Nat.cast_sub (by omega : 1 ≤ a)]
      exact_mod_cast (by omega : max 3 (d-1) ≤ a-1)
    · simp [highMark,h]

theorem whole_upper (xs : Blocks) (d : ℕ) (Y : List ℕ) (hy : ∀ a ∈ Y, d ≤ a) :
    (scale:ℚ) * ((fixed xs ++ Y).map highMark).sum ≤
      ((upper xs + Y.length * up scale (max 3 (d-1)) : ℕ) : ℚ) := by
  rw [List.map_append,List.sum_append,mul_add,Nat.cast_add,Nat.cast_mul]
  exact add_le_add (fixed_upper xs) (unknown_upper d Y hy)

theorem whole_lower (xs : Blocks) (Y : List ℕ) (hx : ∀ a ∈ fixed xs, 2 ≤ a)
    (hy : ∀ a ∈ Y, 2 ≤ a) (hw : (fixed xs ++ Y).sum = 1169) :
    ((lower xs + (Y.length * Y.length * scale) / (1169 - weight xs - Y.length) : ℕ) : ℚ)
      ≤ (scale:ℚ) * ((fixed xs ++ Y).map recip).sum := by
  rw [List.sum_append] at hw
  rw [List.map_append,List.sum_append,mul_add,Nat.cast_add]
  apply add_le_add (fixed_lower xs hx)
  rw [weight_eq,show 1169 - (fixed xs).sum = Y.sum by omega]
  refine (down _ _).trans (le_trans (le_of_eq ?_)
    (mul_le_mul_of_nonneg_left (jensen Y hy) (by positivity)))
  have hl := min_weight 2 Y hy
  rw [Nat.cast_sub (by omega : Y.length ≤ Y.sum),Nat.cast_mul,Nat.cast_mul]
  ring

end NewSpider.OneSearch
