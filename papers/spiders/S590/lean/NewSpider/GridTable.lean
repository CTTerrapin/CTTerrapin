import NewSpider.GridCells

/-! # The total is an upper bound for each monotone choice of levels -/
namespace NewSpider.Grid
open DP Full

def input (R : Reward) (q e B : ℕ) : Info :=
  params Nat.choose (prepare R (q+e)) (q+e) (q+2*B) q

@[simp] theorem input_e (R : Reward) (q e B : ℕ) : (input R q e B).e = e := by
  simp [input,params]

@[simp] theorem input_B (R : Reward) (q e B : ℕ) : (input R q e B).B = B := by
  simp [input,params]

structure Levels (q e B : ℕ) (u : ℕ → ℕ → ℕ) : Prop where
  cols : ∀ i, Monotone (u i)
  rows : ∀ j, Monotone (fun i => u i j)
  zero : u 0 0 = 0
  last : u q e = B

variable {q e B : ℕ} {u : ℕ → ℕ → ℕ}

def term (R : Reward) (q e i j level : ℕ) : ℚ :=
  rate (q.choose i * e.choose j) ((q+e).choose (i+j)) (get (R (i+j)) (i+2*level))

theorem cell_gain (R : Reward) (hu : Levels q e B u)
    (i j : ℕ) (hi : i ≤ q) (hj : j ≤ e) (a : Table) (ha : Sized a B e) :
    Sized (cell (input R q e B) i j a) B e ∧
      value a (u i) + term R q e i j (u i j) ≤ value (cell (input R q e B) i j a) (u i) := by
  let p := input R q e B
  have hvalid : ValidCell p (u i) i j := by
    refine ⟨hu.cols i,by simpa [p],?_,?_,?_⟩
    · rw [show p.B = B from input_B _ _ _ _,← hu.last]
      exact ((hu.cols i) hj).trans ((hu.rows e) hi)
    · intro h
      rw [show i=0 by omega,show j=0 by omega,hu.zero]
    · change i+j = q+e → i+2*u i j = q+2*B
      intro h
      rw [show i=q by omega,show j=e by omega,hu.last]
  let v := get (R (i+j)) (i+2*u i j)
  have hden := Nat.choose_pos (show i+j ≤ q+e by omega)
  have hb := entries_gain (u i) i j (q.choose i * e.choose j) _ v hvalid hden a
    (by simpa [p]) (fetch p.rs (i+j))
  rw [show p.B=B from input_B _ _ _ _,show p.e=e from input_e _ _ _ _] at hb
  simp only [cell,input_e,show (input R q e B).q=q by rfl,
    show (input R q e B).m = q+e by rfl,show (input R q e B).C=Nat.choose by rfl]
  refine ⟨hb.1,le_trans ?_ hb.2⟩
  apply add_le_add le_rfl
  change rate (q.choose i * e.choose j) ((q+e).choose (i+j)) v ≤ _
  by_cases hz : v=0
  · simp [hz,indicator,rate]
  · have hs : (i+2*u i j,v) ∈ fetch p.rs (i+j) := by
      change _ ∈ fetch (prepare R (q+e)) (i+j)
      rw [fetch_prepare _ _ _ (by omega)]
      exact mem_sparse _ _ hz
    rw [indicator,if_pos hs]

theorem row_gain (R : Reward) (hu : Levels q e B u)
    (i : ℕ) (hi : i ≤ q) (a : Table) (ha : Sized a B e) :
    Sized (row (input R q e B) i a) B e ∧
      value a (u i) + (∑ j ∈ Finset.range (e+1), term R q e i j (u i j)) ≤
        value (row (input R q e B) i a) (u i) := by
  unfold row
  rw [input_e]
  suffices ∀ n, n ≤ e+1 →
      let b := (List.range n).foldl (fun b j => cell (input R q e B) i j b) a
      Sized b B e ∧ value a (u i) + (∑ j ∈ Finset.range n, term R q e i j (u i j)) ≤
        value b (u i) from this _ le_rfl
  intro n
  induction n with
  | zero => intro; simp [ha]
  | succ n ih =>
    intro hn
    obtain ⟨hsize,hval⟩ := ih (by omega)
    obtain ⟨hsize',hval'⟩ := cell_gain R hu i n hi (by omega) _ hsize
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,
      Finset.sum_range_succ,← add_assoc]
    exact ⟨hsize',(add_le_add hval le_rfl).trans hval'⟩

theorem table_bound (R : Reward) (hu : Levels q e B u) :
    (∑ i ∈ Finset.range (q+1), ∑ j ∈ Finset.range (e+1), term R q e i j (u i j))
       ≤ (total (table (input R q e B)) : ℚ) := by
  let p := input R q e B
  let a (n : ℕ) := (List.range n).foldl (fun a i => row p i a) (init p)
  have hinit : Sized (init p) B e := by
    constructor
    · simp [p,init]
    intro i hi
    simp only [init,Array.size_replicate] at hi
    rw [show p.B = B from input_B _ _ _ _] at hi
    simp [col,init,Array.getElem?_replicate,hi,p]
  have aux (n : ℕ) (hn : n ≤ q+1) :
      Sized (a n) B e ∧
      (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (e+1), term R q e i j (u i j))
        ≤ value (a n) (u n) := by
    induction n with
    | zero =>
      refine ⟨hinit,?_⟩
      rw [Finset.sum_range_zero]
      unfold value eval
      apply Finset.sum_nonneg
      intro t _
      apply Finset.sum_nonneg
      intro j _
      unfold credit
      split <;> first | exact le_rfl | exact Nat.cast_nonneg _
    | succ n ih =>
      obtain ⟨hsize,hval⟩ := ih (by omega)
      have he : a (n+1) = row p n (a n) := by simp [a,List.range_succ]
      obtain ⟨hsize',hval'⟩ := row_gain R hu n (by omega) _ hsize
      rw [he,Finset.sum_range_succ]
      exact ⟨hsize',((add_le_add hval le_rfl).trans hval').trans
        (value_mono _ (fun j => (hu.rows j) (Nat.le_succ n)))⟩
  exact (aux _ le_rfl).2.trans (value_total _ _)

end NewSpider.Grid
