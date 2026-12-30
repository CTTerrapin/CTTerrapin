import NewSpider.Interleave
import NewSpider.OneBase
import NewSpider.Bridge

/-!
# No singletons. Reduction to the normalized six-target cost

Splitting after a nonempty labelled prefix incurs the product of its two
mean marks divided by the overall mean. The two positive cuts at weights
two and three each select just one part. Reversal doubles the budget and
introduces the second set of three targets.
-/
namespace NewSpider.Zero
open G45 G45.Norm

def budget (L z y : ℕ) (a : ℚ) : ℚ :=
  1 + 2*(z:ℚ)/((L:ℚ)-1)*(1-2/(L*a)) +
    3*(y:ℚ)/(2*((L:ℚ)-1))*(1-3/(2*L*a))

def F (j k : ℕ) (u v : ℚ) : ℚ :=
  u*v / (((j:ℚ)*u+(k:ℚ)*v)/((j:ℚ)+k))

def target (s : ℕ) : Prop := (577 ≤ s ∧ s ≤ 579) ∨ (591 ≤ s ∧ s ≤ 593)
instance (s : ℕ) : Decidable (target s) := by unfold target; infer_instance

def capped (I U : List ℕ) : ℚ :=
  A (I++U) - ((U.count 3 : ℚ)/((I.length:ℚ)+U.length))/6

def charge (g : List ℕ → List ℕ → ℚ) (I J U V : List ℕ) : ℚ :=
  if target (I.sum+U.sum) then
    F (I.length+U.length) (J.length+V.length) (g I U) (g J V) else 0

def threshold (L z y hidden : ℕ) (a : ℚ) : ℚ :=
  2 * budget L z y a - 2*(1+(z:ℚ)/((L:ℚ)-1))*hidden/(3*L)

theorem mean_bounds (M : List ℕ) (hM : ∀ d ∈ M, 2 ≤ d) : 1 ≤ A M ∧ A M ≤ 2 := by
  have hsum : 0 ≤ (M.map recip).sum ∧ (M.map recip).sum ≤ M.length := by
    induction M with
    | nil => simp
    | cons a M ih =>
      obtain ⟨hl,hu⟩ := ih (fun d hd => hM d (List.mem_cons_of_mem _ hd))
      have hd : (2 : ℚ) ≤ a := by exact_mod_cast hM a List.mem_cons_self
      have hp : (0:ℚ) < (a:ℚ)-1 := by linarith
      have ht : (1:ℚ)/((a:ℚ)-1) ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,recip]
      exact ⟨add_nonneg (div_nonneg zero_le_one hp.le) hl,by linarith⟩
  by_cases hm : M = []
  · simp [hm,A]
  have hn : (0:ℚ) < M.length := by exact_mod_cast List.length_pos_of_ne_nil hm
  exact ⟨le_add_of_nonneg_right (div_nonneg hsum.1 hn.le),by
    have : (M.map recip).sum / M.length ≤ 1 := (div_le_iff₀ hn).mpr (by simpa using hsum.2)
    unfold A
    linarith⟩

theorem mean_without_three {M V : List ℕ} (hL : 2 ≤ M.length)
    (hp : (3::V).Perm M) :
    A V = ((M.length : ℚ)*A M-3/2)/((M.length : ℚ)-1) := by
  have hv := hp.length_eq
  rw [List.length_cons] at hv
  have hv' : (0:ℚ) < V.length := by exact_mod_cast (show 0 < V.length by omega)
  have hp' : 0 < (V.length:ℚ)+1 := by positivity
  rw [← mean_perm hp,A,A,← hv,List.length_cons,List.map_cons,List.sum_cons]
  norm_num [recip]
  field_simp
  ring

theorem three_fee (M : List ℕ) (hM : ∀ d ∈ M, 2 ≤ d) (hl : 2 ≤ M.length) :
    ((cuts M).map (fee 0 3)).sum =
      (M.count 3 : ℚ) * ((3/2)*(((M.length:ℚ)*A M-3/2)/((M.length:ℚ)-1))/M.length) := by
  rw [← S590.One.sum_pick_three M hM]
  apply sum_match
  intro q h
  have hp := perm_cut M q h
  have hlen := hp.length_eq
  rw [List.length_append] at hlen
  simp only [fee,if_true,hlen]
  by_cases he : q.1.sum = 3
  · have hz := S590.One.eq_three _ (cut_bound hM q h).1 he
    rw [hz] at hp
    change (3::q.2).Perm M at hp
    rw [if_pos he,if_pos he,hz,mean_without_three hl hp,
      show A [3] = 3/2 by norm_num [A,recip]]
    simp
  · simp [he]

theorem positive (M : List ℕ) (hM : ∀ d ∈ M, 2 ≤ d) (hl : 2 ≤ M.length) :
    pathD M + cut 1 M + cut 2 M + cut 3 M =
      H M * A M * budget M.length (M.count 2) (M.count 3) (A M) := by
  have hp := pair_pos path0 path1 0 (by decide) M hM hl
  change pathD M + cut 1 M + cut 2 M = _ at hp
  have hc := cut_eq path0 path1 M hM 0 3 (by decide)
  change cut 3 M = _ at hc
  rw [hp,hc,three_fee M hM hl]
  simp only [budget,reward,if_true,Spider6053.R0]
  have hlen : (1:ℚ) < M.length := by exact_mod_cast (show 1 < M.length by omega)
  have hlen' : (0:ℚ) < M.length := by linarith
  have hden : (0:ℚ) < (M.length:ℚ) - 1 := by linarith
  have ha : 0 < A M := lt_of_lt_of_le zero_lt_one (mean_bounds M hM).1
  field_simp
  ring

def cost (M U V : List ℕ) : ℚ :=
  if target U.sum then A U * A V / A M else 0

theorem deductions (M : List ℕ) (hM : ∀ d ∈ M, 2 ≤ d) (hw : M.sum = 1170) :
    H M * A M * mass M (cost M) = 2 * (cut 577 M + cut 578 M + cut 579 M) := by
  let g := fun U V : List ℕ => if 577 ≤ U.sum ∧ U.sum ≤ 579 then A U * A V / A M else 0
  have he : mass M (cost M) = 2 * mass M g := by
    rw [two_mul]
    conv => rhs; rhs; rw [mass_symm]
    rw [← mass_add]
    apply mass_congr
    intro U V h
    have hs : U.sum + V.sum = M.sum := List.sum_append.symm.trans (cuts_perm h).sum_eq
    unfold cost target g
    split_ifs <;> first | omega | ring1
  rw [he,mul_left_comm]
  apply congrArg ((2:ℚ) * ·)
  have hc (s : ℕ) : cut s M = H M * ((cuts M).map (fee 0 s)).sum :=
    cut_eq path0 path1 M hM 0 s (by decide)
  rw [hc,hc,hc,← mul_add,← mul_add,mul_assoc]
  apply congrArg (H M * ·)
  rw [mass,← List.sum_map_mul_left,← List.sum_map_add,← List.sum_map_add]
  apply sum_match
  intro q h
  have hl := (cuts_perm h).length_eq
  rw [List.length_append] at hl
  have ha : 0 < A M := lt_of_lt_of_le zero_lt_one (mean_bounds M hM).1
  simp only [g,mul_div_assoc,fee,if_true,hl]
  split_ifs <;> first | omega | simp [← mul_div_assoc,mul_div_cancel₀ _ ha.ne']

theorem nonneg (M : List ℕ) (hM : ∀ d ∈ M, 2 ≤ d) (hw : M.sum = 1170) (hl : 2 ≤ M.length)
    (ht : mass M (cost M) ≤ 2 * budget M.length (M.count 2) (M.count 3) (A M)) :
    0 ≤ balance M := by
  have hh := mul_le_mul_of_nonneg_left ht
    (mul_nonneg (H_pos M hM).le (zero_le_one.trans (mean_bounds M hM).1))
  rw [deductions M hM hw,mul_left_comm,← positive M hM hl] at hh
  unfold balance
  linarith only [hh]

theorem length_one (M : List ℕ) (hw : M.sum = 1170) (hl : M.length < 2) :
    0 ≤ balance M := by
  have he : M.length = 1 := by
    have hh : M.length ≠ 0 := fun h => by simp [List.length_eq_zero_iff.mp h] at hw
    omega
  obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp he
  rw [List.sum_singleton] at hw
  subst x
  unfold balance
  rw [path0 [1170] (by simp)]
  norm_num [cut,cuts,H,A,recip]

end NewSpider.Zero
