import ShortExec.Grid
import NewSpider.Full

/-! # Soundness of cancellation at one grid position

Consider a fixed row of a monotone array of levels. Credit in a column
counts if its level is at most the actual level there. Increasing the
row index can only increase this value. Within a row, withdrawing a
credit from a weakly earlier column costs nothing if the current column
has not reached that level. Otherwise the cost is at most the withdrawal.
-/
namespace NewSpider.Grid
open DP Full

def eval {α : Type} [Inhabited α] (a : Array α) (f : ℕ → α → ℚ) : ℚ :=
  ∑ i ∈ Finset.range a.size, f i (a[i]?.getD default)

theorem eval_modify {α : Type} [Inhabited α] (a : Array α) (f : ℕ → α → ℚ)
    (i : ℕ) (g : α → α) (hi : i < a.size) :
    eval (a.modify i g) f + f i (a[i]?.getD default) =
      eval a f + f i (g (a[i]?.getD default)) := by
  unfold eval
  rw [Array.size_modify]
  have hg (x : ℚ) : x = ∑ j ∈ Finset.range a.size, if j=i then x else 0 := by
    simp [hi]
  conv => lhs; rhs; rw [hg (f i (a[i]?.getD default))]
  conv => rhs; rhs; rw [hg (f i (g (a[i]?.getD default)))]
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases he : i = j
  · subst j
    simp [Array.getElem?_modify,Array.getElem?_eq_getElem hi,add_comm]
  · simp [Array.getElem?_modify,he,Ne.symm he]

def credit (u : ℕ → ℕ) (t j v : ℕ) : ℚ := if t ≤ u j then v else 0

def value (a : Table) (u : ℕ → ℕ) : ℚ :=
  eval a (fun t row => eval row (credit u t))

structure Sized (a : Table) (B e : ℕ) : Prop where
  height : a.size = B+2
  width : ∀ i, i < a.size → (col a i).size = e+1

variable {a : Table} {B e : ℕ}

theorem Sized.change (ha : Sized a B e) (i : ℕ) (g : Row → Row)
    (hg : ∀ r, (g r).size = r.size) : Sized (a.modify i g) B e := by
  constructor
  · simpa using ha.height
  intro j hj
  rw [Array.size_modify] at hj
  have h := ha.width j hj
  unfold col at *
  by_cases he : i = j
  · subst i
    simpa [Array.getElem?_modify,Array.getElem?_eq_getElem hj,hg] using h
  · simp [Array.getElem?_modify,he,h]

theorem size_spend (j r v : ℕ) (a : Row) : (spend j r v a).size = a.size := by
  induction j generalizing r v a with
  | zero => rfl
  | succ j ih =>
    cases r with
    | zero => rfl
    | succ r =>
      rw [spend]
      split
      · rfl
      · dsimp only; split <;> simp [ih]

theorem sized_update (ha : Sized a B e) (j r t v : ℕ) : Sized (update a j r t v) B e :=
  (ha.change t (fun row => row.modify j (· + v)) (by simp)).change _ _
    (size_spend _ _ _)

theorem credit_pay (u : ℕ → ℕ) (t j v : ℕ) (a : Row) (hj : j < a.size) :
    eval (a.modify j (·+v)) (credit u t) = eval a (credit u t) + credit u t j v := by
  have hh := eval_modify a (credit u t) j (·+v) hj
  have he (x : ℕ) : credit u t j (x+v) = credit u t j x + credit u t j v := by
    unfold credit
    split <;> simp
  rw [he] at hh
  linarith only [hh]

theorem credit_spend (u : ℕ → ℕ) (hu : Monotone u) (t j origin r v : ℕ) (a : Row)
    (hj : j ≤ origin+1) (ha : j ≤ a.size) :
    eval a (credit u t) ≤ eval (spend j r v a) (credit u t) + credit u t origin v := by
  have hp (v : ℕ) : 0 ≤ credit u t origin v := by unfold credit; split <;> simp
  induction j generalizing r v a with
  | zero => exact le_add_of_nonneg_right (hp _)
  | succ j ih =>
    cases r with
    | zero => exact le_add_of_nonneg_right (hp _)
    | succ r =>
      rw [spend]
      split
      · exact le_add_of_nonneg_right (hp _)
      dsimp only
      split
      · exact ih r v a (by omega) (by omega)
      have he := eval_modify a (credit u t) j (·-v) (by omega)
      change _ + credit u t j (get a j) = _ + credit u t j (get a j - v) at he
      have hh := ih r (v-get a j) (a.modify j (·-v)) (by omega)
        (by rw [Array.size_modify]; omega)
      have ht : credit u t j (get a j) + credit u t origin (v-get a j) ≤
          credit u t j (get a j-v) + credit u t origin v := by
        have hle := hu (show j ≤ origin by omega)
        unfold credit
        split_ifs <;> first | omega | exact_mod_cast (by omega :
          get a j + (v-get a j) ≤ get a j - v + v) | norm_num
      linarith only [he,hh,ht]

theorem update_gain (ha : Sized a B e) (u : ℕ → ℕ) (hu : Monotone u)
    (j r t v : ℕ) (hj : j ≤ e) (ht : t ≤ B) :
    value a u + (if u j = t then (v:ℚ) else 0) ≤ value (update a j r t v) u := by
  let b := a.modify t (fun row => row.modify j (· + v))
  have hb : Sized b B e := ha.change _ _ (by simp)
  have h₁ := eval_modify a (fun k row => eval row (credit u k)) t
    (fun row => row.modify j (· + v)) (by rw [ha.height]; omega)
  change value b u + eval (col a t) (credit u t) =
    value a u + eval ((col a t).modify j (· + v)) (credit u t) at h₁
  rw [credit_pay _ _ _ _ _ (by rw [ha.width t (by rw [ha.height]; omega)]; omega)] at h₁
  have h₂ := eval_modify b (fun k row => eval row (credit u k)) (t+1)
    (spend (j+1) r v) (by rw [hb.height]; omega)
  change value (update a j r t v) u + eval (col b (t+1)) (credit u (t+1)) =
    value b u + eval (spend (j+1) r v (col b (t+1))) (credit u (t+1)) at h₂
  have h₃ := credit_spend u hu (t+1) (j+1) j r v (col b (t+1)) le_rfl
    (by rw [hb.width _ (by rw [hb.height]; omega)]; omega)
  have h₄ : credit u t j v = (if u j = t then (v:ℚ) else 0) + credit u (t+1) j v := by
    unfold credit
    split_ifs <;> first | omega | ring1
  linarith only [h₁,h₂,h₃,h₄]

theorem value_mono (a : Table) {u v : ℕ → ℕ} (huv : ∀ j, u j ≤ v j) :
    value a u ≤ value a v := by
  unfold value eval
  apply Finset.sum_le_sum
  intro t _
  apply Finset.sum_le_sum
  intro j _
  unfold credit
  have := huv j
  split_ifs <;> first | omega | exact le_rfl | exact Nat.cast_nonneg _

end NewSpider.Grid
