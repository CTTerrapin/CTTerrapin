import NewSpiderExec.DP
import NewSpider.Telescope

/-!
# Soundness of the integer deletion calculation
It suffices to majorize each predecessor by an affine function. Its
coefficient of the excess may have either sign. Summing over labelled
deletions fixes the mean exactly.
-/
namespace NewSpider.DP
open G45

structure ValidProject (proj : Projector) : Prop where
  size : ∀ h p, (proj h p).size = p.size
  support : ∀ {h t : ℕ}, 0 < h → ∀ p : Row, t < p.size →
    ∃ a b : ℚ, (∀ i : ℕ, i ≤ t → (get p i : ℚ) ≤ a + b * (i:ℚ)) ∧
    (h:ℚ)*a + b*((h:ℚ)-1)*t ≤ (h:ℚ) * (get (proj h p) t : ℚ)

def ex (σ : ℕ → ℕ) (U : List ℕ) := (U.map σ).sum

theorem ex_split {U V M : List ℕ} (hp : (U++V).Perm M) (σ : ℕ → ℕ) :
    ex σ U + ex σ V = ex σ M := by
  simpa only [ex,List.map_append,List.sum_append] using (hp.map σ).sum_eq

private theorem affine_sum (σ : ℕ → ℕ) (U : List ℕ) (a b : ℚ) :
    (U.map fun d => a+b*((ex σ U:ℚ)-(σ d:ℚ))).sum =
      U.length*a+b*((U.length:ℚ)-1)*ex σ U := by
  have he (W : List ℕ) (z : ℚ) :
      (W.map fun d => a+b*(z-(σ d:ℚ))).sum =
        W.length*(a+b*z)-b*ex σ W := by
    induction W with
    | nil => simp [ex]
    | cons d W ih =>
      rw [List.map_cons,List.sum_cons,ih]
      simp only [List.length_cons,ex,List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_one]
      ring
  rw [he]
  ring

theorem delete {proj : Projector} (ok : ValidProject proj)
    (σ : ℕ → ℕ) {U : List ℕ} {h : ℕ} (hU : U.length = h+1)
    (p : Row) (ht : ex σ U < p.size) :
    prior (fun X => (get p (ex σ X) : ℚ)) U ≤
      (get (proj (h+1) p) (ex σ U) : ℚ) := by
  obtain ⟨a,b,hb,ha⟩ := ok.support (Nat.succ_pos h) p ht
  have hpos : (0:ℚ) < U.length := by rw [hU]; positivity
  rw [prior,div_le_iff₀ hpos,mul_comm _ (U.length:ℚ)]
  calc
    _ ≤ pick U (fun d _ => a+b*((ex σ U:ℚ)-(σ d:ℚ))) := by
      apply pick_le
      intro d X hd
      have he : σ d + ex σ X = ex σ U := (hd.map σ).sum_eq
      have eq : (ex σ U:ℚ) - σ d = (ex σ X:ℚ) := by rw [← he,Nat.cast_add,add_sub_cancel_left]
      rw [eq]
      exact hb _ (by omega)
    _ = _ := pick_eq U _ (fun d => a+b*((ex σ U:ℚ)-(σ d:ℚ))) (by intros; rfl)
    _ ≤ _ := by rw [affine_sum,hU]; exact ha

theorem run_size {proj : Projector} (ok : ValidProject proj) {add : AddRow} {start E : ℕ}
    (size : ∀ h (p : Row), p.size = E+1 → (add h p).size = E+1)
    (h : ℕ) : (run proj add start E h).size = E+1 := by
  induction h with
  | zero =>
    rw [run,next]
    split
    · simp
    apply size
    rw [if_pos (by omega),Array.size_replicate]
  | succ h ih =>
    rw [run,next]
    split
    · simp
    apply size
    split
    · simp
    rw [ok.size,ih]

private theorem get_zero (n t : ℕ) : get (Array.replicate n 0) t = 0 := by
  simp [get,Array.getElem?_replicate]; split <;> rfl

def potential (proj : Projector) (add : AddRow) (start E : ℕ) (σ : ℕ → ℕ) : Potential :=
  fun U => (get (run proj add start E U.length) (ex σ U) : ℚ)

private theorem prior_run {proj : Projector} (ok : ValidProject proj)
    {add : AddRow} {start E : ℕ} {σ : ℕ → ℕ}
    (size : ∀ h (p : Row), p.size = E+1 → (add h p).size = E+1)
    (U : List ℕ) (ht : ex σ U ≤ E) :
    ∃ p : Row, p.size = E+1 ∧
      prior (potential proj add start E σ) U ≤ (get p (ex σ U) : ℚ) ∧
      (U.length ≤ start → p = Array.replicate (E+1) 0) ∧
      (start ≤ U.length → run proj add start E U.length = add U.length p) := by
  let zero := Array.replicate (E+1) 0
  by_cases h : U.length ≤ start
  · refine ⟨zero,Array.size_replicate,?_,fun _ => rfl,?_⟩
    · have hv : ∀ d X, (d::X).Perm U → potential proj add start E σ X = 0 := by
        intro d X hp
        have hl := hp.length_eq
        rw [List.length_cons] at hl
        have he : run proj add start E X.length = zero := by
          have hx : X.length < start := by omega
          cases hX : X.length with
          | zero => rw [run,next,if_pos (by omega)]
          | succ n => rw [run,next,if_pos (by omega)]
        rw [potential,he,get_zero,Nat.cast_zero]
      rw [prior,pick_congr _ _ (fun _ _ => 0) hv,pick_const,mul_zero,zero_div]
      positivity
    · intro hl
      have hh : U.length = start := by omega
      rw [hh]
      cases start <;> simp [run,next,zero]
  · have hl : 0 < U.length := by omega
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
    have hp := run_size (start := start) ok size j
    refine ⟨proj (j+1) (run proj add start E j), (ok.size _ _).trans hp, ?_, by omega, ?_⟩
    · have hh := delete ok σ hj (run proj add start E j) (by omega)
      refine le_trans (le_of_eq ?_) hh
      apply congrArg (· / (U.length:ℚ))
      apply pick_congr
      intro d X he
      have hx := he.length_eq
      rw [List.length_cons] at hx
      simp only [potential, show X.length = j by omega]
    · intro _
      rw [hj,run,next,if_neg (by omega),if_neg (by omega)]

theorem finish_ok {a b : Row} {m E cap i j : ℕ} (h : finish a b m E cap = true)
    (he : i+j=E) (hz : m ≤ 1 → j = 0) :
    (get a i : ℚ) + get b j ≤ (cap : ℚ) := by
  suffices get a i + get b j ≤ cap by exact_mod_cast this
  rw [finish] at h
  split at h
  · next hm => rw [hz hm,show i = E by have := hz hm; omega]; exact of_decide_eq_true h
  · have hi := List.all_eq_true.mp h i (List.mem_range.mpr (by omega))
    rw [show E-i=j by omega] at hi
    exact of_decide_eq_true hi

theorem verify_sound {proj : Projector} (ok : ValidProject proj)
    {add : AddRow} {start m E cap : ℕ} {σ : ℕ → ℕ} {M : List ℕ}
    (hm : M.length = m) (he : ex σ M = E)
    (f : List ℕ → List ℕ → ℚ)
    (sym : ∀ U V, (U++V).Perm M → f U V = f V U)
    (size : ∀ h (p : Row), p.size = E+1 → (add h p).size = E+1)
    (early : ∀ U V, (U++V).Perm M → U.length < start → f U V = 0)
    (row : ∀ U V, (U++V).Perm M → start ≤ U.length → U.length ≤ (m+1)/2 →
      ∀ p : Row, p.size = E+1 →
      half m U.length (f U V) + get p (ex σ U) ≤ (get (add U.length p) (ex σ U) : ℚ))
    (h : verify proj add start m E cap = true) :
    mass M f ≤ (cap:ℚ) := by
  apply half_bound M f (potential proj add start E σ) _ sym
  · intro U V hp hk
    have ht := ex_split hp σ
    obtain ⟨p,hs,hp',hz,ha⟩ := prior_run (start := start) (E := E) (σ := σ)
      ok size U (by omega)
    refine (add_le_add_left hp' _).trans ?_
    rw [hm,potential]
    by_cases h0 : U.length < start
    · rw [early _ _ hp h0,hz h0.le,get_zero,Nat.cast_zero]
      have eq : half m U.length 0 = 0 := by simp [half]
      rw [eq,add_zero]
      positivity
    · rw [ha (by omega)]
      exact row U V hp (by omega) (by omega) p hs
  · intro U V hp hk
    have hv := hp.length_eq
    rw [List.length_append] at hv
    have ht := ex_split hp σ
    rw [verify] at h
    have ha : run proj add start E ((m+1)/2) =
        if (m+1)/2 = m/2 then run proj add start E (m/2)
        else next proj add start E (m/2+1) (run proj add start E (m/2)) := by
      split
      · next eq => rw [eq]
      · rw [show (m+1)/2=m/2+1 by omega,run]
    simp only [potential, show U.length = (m+1)/2 by omega, show V.length = m/2 by omega, ha]
    apply finish_ok h (by omega)
    intro hm'
    have hV : V = [] := List.length_eq_zero_iff.mp (by omega)
    simp [hV,ex]

end NewSpider.DP
