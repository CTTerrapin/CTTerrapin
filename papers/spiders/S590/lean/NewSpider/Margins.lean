import T1.GraphBase
import Groups.Label
import Spider6053.NegTransfer
import Spider6053.ProductPath
import Spider6053.SpecPath

/-!
# The three illustrative ratios for six fives and a variable number of fours

Both coefficients below are taken in the original elementary polynomial
ring indexed by the natural numbers. The projection to three generators
preserves precisely the required coefficient. The path recurrence and
product identity then reduce it to a small exact integer calculation.
-/
namespace NewSpider.Margins
open MvPolynomial Spider6053.Negative
open G45 (labE labP)

noncomputable section

def pattern (x y : ℕ) : ℕ →₀ ℕ := Finsupp.single 4 x + Finsupp.single 5 y

def index (b : ℕ) := pattern ((2*b-12)/4) 6

def pathCoefficient (b : ℕ) : ℤ := coeff (index b) (labP (2*b+18))

def spiderCoefficient (b : ℕ) : ℤ :=
  coeff (index b) (T1.spiderExpr labP (b+14) b 3)

def ratio (b : ℕ) : ℚ := (spiderCoefficient b : ℚ) / pathCoefficient b

/-- Evaluating the elementary polynomial gives exactly the path on
the indicated number of vertices, on every finite palette. -/
theorem path_eval {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] (x : ι → R) (n : ℕ) :
    aeval (Spider.elem x) (labP n) = Spider.path x n := by
  have he (k : ℕ) : aeval (Spider.elem x) (labE k) = Spider.elem x k := by
    by_cases hk : k = 0
    · rw [labE,if_pos hk,map_one,hk,Spider.elem_zero]
    · rw [labE,if_neg hk,aeval_X]
  rw [← T1.eval_path,labP,Spider.ev,Spider.ev,map_list_sum,List.map_map]
  simp only [Function.comp_def,map_mul,map_intCast,map_list_prod,List.map_map,he]

/-- The numerator polynomial is the elementary expression of the
chromatic symmetric function of the specified spider. -/
theorem spider_eval {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R]
    (x : ι → R) (b : ℕ) :
    aeval (Spider.elem x) (T1.spiderExpr labP (b+14) b 3) =
    Spider.chromatic x (b+14) b 3 := by
  rw [Spider.chromatic_eq_spider,T1.spider_expr]
  simp only [T1.spiderExpr,map_sub,map_add,map_sum,map_mul,path_eval]

private def project (d : ℕ) : MvPolynomial (Fin 3) ℤ :=
  if d = 4 then X 0 else if d = 5 then X 1 else if d = 6 then X 2 else 0

private theorem const_test (x y : ℕ) : 0 = exp3 x y 0 ↔ 0 = pattern x y := by
  have he : exp3 0 0 0 = 0 := (exp3_eta 0)
  constructor
  · intro h
    rw [← he,exp3_inj] at h
    simp [pattern,← h.1,← h.2.1]
  · intro h
    have hx := DFunLike.congr_fun h 4
    have hy := DFunLike.congr_fun h 5
    simp [pattern] at hx hy
    rw [← hx,← hy,he]

private theorem lower_four (x y : ℕ) :
    pattern x y - Finsupp.single 4 1 = pattern (x-1) y := by
  ext d
  by_cases h : 4 = d
  · subst d; simp [pattern]
  · simp [pattern,Finsupp.single_apply,h]

private theorem lower_five (x y : ℕ) :
    pattern x y - Finsupp.single 5 1 = pattern x (y-1) := by
  ext d
  by_cases h : 5 = d
  · subst d; simp [pattern]
  · simp [pattern,Finsupp.single_apply,h]

theorem projection (f : MvPolynomial ℕ ℤ) (x y : ℕ) :
    coeff (exp3 x y 0) (aeval project f) = coeff (pattern x y) f := by
  induction f using MvPolynomial.induction_on generalizing x y with
  | C a =>
    rw [aeval_C,show algebraMap ℤ (MvPolynomial (Fin 3) ℤ) a = C a by rfl]
    simp only [coeff_C,const_test]
  | add f g hf hg => rw [map_add,coeff_add,coeff_add,hf,hg]
  | mul_X p d ih =>
    rw [map_mul,aeval_X,mul_comm _ (project d),coeff_mul_X']
    by_cases hd : d = 4
    · subst d
      rw [project,if_pos rfl,coeff3_X₀,ih,lower_four]
      simp [Finsupp.mem_support_iff,pattern]
    by_cases he : d = 5
    · subst d
      rw [project,if_neg (by decide),if_pos rfl,coeff3_X₁,ih,lower_five]
      simp [Finsupp.mem_support_iff,pattern]
    have hz : d ∉ (pattern x y).support := by
      simp [Finsupp.mem_support_iff,pattern,Finsupp.single_apply,Ne.symm hd,Ne.symm he,hd,he]
    rw [if_neg hz,project,if_neg hd,if_neg he]
    split
    · rw [coeff3_X₂,if_pos rfl]
    · rw [zero_mul,coeff_zero]

end

private def data (b : ℕ) : Witness := ⟨b,2*b+18,4,(2*b-12)/4,5,6,0,0⟩

private theorem project_path (b n : ℕ) :
    aeval project (labP n) = P (data b) n := by
  have h (k : ℕ) : aeval project (labE k) = spec (data b) k := by
    by_cases hk : k = 0
    · simp [labE,spec,hk]
    · rw [labE,if_neg hk,aeval_X,spec,if_neg hk]
      rfl
  rw [labP,P,Spider.ev,Spider.ev,map_list_sum,List.map_map]
  simp only [Function.comp_def,map_mul,map_intCast,map_list_prod,List.map_map,h]

private def den (C : ℕ → ℕ → ℕ) (w : Witness) : ℤ :=
  pathCoeff C w w.x w.y w.z

private def num (C : ℕ → ℕ → ℕ) (w : Witness) : ℤ :=
  den C w + ((productCoeff C w 1:ℤ) + productCoeff C w 2 + productCoeff C w 3) -
    ((productCoeff C w (w.b+1):ℤ) + productCoeff C w (w.b+2) + productCoeff C w (w.b+3))

private theorem exact_coefficients (b : ℕ) (hv : valid (data b)) :
    pathCoefficient b = den Nat.choose (data b) ∧
    spiderCoefficient b = num Nat.choose (data b) := by
  let w := data b
  have hp := pathCoeff_eq w hv (P w) (P_step w hv)
  have hm := productCoeff_eq w hv (P w) hp
  have hn := hp w.n w.x w.y w.z le_rfl
  rw [if_pos hv.2.2.2.2] at hn
  constructor
  · rw [pathCoefficient,index,← projection,project_path b]
    exact hn
  · rw [spiderCoefficient,index,← projection]
    simp only [T1.spiderExpr,map_sub,map_add,map_sum,map_mul,project_path b,
      Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
    rw [show b+14+b+3+1=w.n by simp [w,data];omega,coeff_sub,coeff_add,
      coeff_add,coeff_add,coeff_add,coeff_add]
    change coeff (exp3 w.x w.y w.z) (P w w.n) +
      (coeff (exp3 w.x w.y w.z) (P w 1 * P w (w.n-1)) +
       coeff (exp3 w.x w.y w.z) (P w 2 * P w (w.n-2)) +
       coeff (exp3 w.x w.y w.z) (P w 3 * P w (w.n-3))) -
      (coeff (exp3 w.x w.y w.z) (P w (w.b+1) * P w (w.n-(w.b+1))) +
       coeff (exp3 w.x w.y w.z) (P w (w.b+2) * P w (w.n-(w.b+2))) +
       coeff (exp3 w.x w.y w.z) (P w (w.b+3) * P w (w.n-(w.b+3)))) = _
    rw [hn,hm,hm,hm,hm,hm,hm]
    rfl

private theorem choose_eq : fallback = Nat.choose := by
  funext n k
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [fallback,ih,Nat.succ_mul_choose_eq,Nat.mul_div_cancel _ (by omega)]

private def Check (b : ℕ) (u v : ℤ) : Prop :=
  valid (data b) ∧ 0 < den fallback (data b) ∧ 0 < v ∧
    num fallback (data b) * v = u * den fallback (data b)

private instance (b : ℕ) (u v : ℤ) : Decidable (Check b u v) := by unfold Check; infer_instance

private theorem verified (b : ℕ) (u v : ℤ) (hc : Check b u v) :
    0 < pathCoefficient b ∧ ratio b = (u:ℚ) / v := by
  obtain ⟨hv,hd,hv',he⟩ := hc
  obtain ⟨h₁,h₂⟩ := exact_coefficients b hv
  rw [← choose_eq] at h₁ h₂
  rw [ratio,h₁,h₂]
  refine ⟨hd,?_⟩
  exact (div_eq_div_iff (by exact_mod_cast hd.ne') (by exact_mod_cast hv'.ne')).mpr
    (by exact_mod_cast he)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem margin512 : 0 < pathCoefficient 512 ∧ ratio 512 = -29119121 / 12637311109376 := by
  simpa only [Int.cast_neg, Int.cast_ofNat] using
    verified 512 (-29119121) 12637311109376 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem margin516 : 0 < pathCoefficient 516 ∧ ratio 516 = 112229567 / 79442099143680 := by
  simpa only [Int.cast_ofNat] using
    verified 516 112229567 79442099143680 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem margin576 : 0 < pathCoefficient 576 ∧ ratio 576 = 3496903513 / 76772903407200 := by
  simpa only [Int.cast_ofNat] using
    verified 576 3496903513 76772903407200 (by decide +kernel)

end NewSpider.Margins
