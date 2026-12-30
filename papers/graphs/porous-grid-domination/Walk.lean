import Grid
namespace Grid
open Kind
def Adj (g : Kind) (p q : Pt) : Prop :=
  p ≠ q ∧ gap p.1 q.1 ≤ 1 ∧ gap p.2 q.2 ≤ 1 ∧
  (g = king ∨ (p.1 ≤ q.1 ∧ p.2 ≤ q.2) ∨ (q.1 ≤ p.1 ∧ q.2 ≤ p.2))

inductive Walk (g : Kind) (w h : ℕ) : Pt → Pt → ℕ → Prop
  | nil {p} : p ∈ box w h → Walk g w h p p 0
  | step {p u q l} : p ∈ box w h → Adj g p u → Walk g w h u q l → Walk g w h p q (l+1)

lemma gap_le (i j d : ℕ) : gap i j ≤ d ↔ i ≤ j + d ∧ j ≤ i + d := by
  unfold gap
  omega

lemma gap_lt (i j d : ℕ) : gap i j < d ↔ i < j + d ∧ j < i + d := by
  unfold gap
  omega

theorem walk_lower {g w h p q l} (a : Walk g w h p q l) : dist g p q ≤ l := by
  induction a with
  | nil => cases g <;> simp [dist, gap, Nat.add_comm]
  | step _ edge _ ih =>
    cases g <;> simp [Adj,dist,gap_le,max_le_iff] at edge ih ⊢ <;> omega

private def toward (i j : ℕ) := if i < j then i+1 else if j < i then i-1 else i

private lemma step_exists {g : Kind} {w h : ℕ} {p q : Pt} (hp : p ∈ box w h)
    (hq : q ∈ box w h) (hne : p ≠ q) :
    ∃ u ∈ box w h, Adj g p u ∧ dist g u q < dist g p q := by
  rw [mem_box] at hp hq
  simp only [Ne, Prod.ext_iff, not_and] at hne
  let d := dist g p q
  have hd : dist g p q ≤ d := le_refl _
  change ∃ u ∈ box w h, Adj g p u ∧ dist g u q < d
  clear_value d
  cases g with
  | king =>
    refine ⟨(toward p.1 q.1, toward p.2 q.2), ?_⟩
    simp [toward, Adj, dist, Ne, Prod.ext_iff, gap_le, gap_lt, max_lt_iff, max_le_iff] at hd ⊢
    split_ifs <;> omega
  | slant =>
    by_cases hcross : (p.1 < q.1 ∧ q.2 < p.2) ∨ (q.1 < p.1 ∧ p.2 < q.2)
    · refine ⟨(toward p.1 q.1, p.2), ?_⟩
      simp [toward, Adj, dist, Ne, Prod.ext_iff, gap_le, gap_lt, max_lt_iff, max_le_iff] at hd ⊢
      split_ifs <;> omega
    · refine ⟨(toward p.1 q.1, toward p.2 q.2), ?_⟩
      simp [toward, Adj, dist, Ne, Prod.ext_iff, gap_le, gap_lt, max_lt_iff, max_le_iff] at hd ⊢
      split_ifs <;> omega

theorem walk_exact {g : Kind} {w h : ℕ} {p q : Pt} (hp : p ∈ box w h)
    (hq : q ∈ box w h) : Walk g w h p q (dist g p q) := by
  suffices ∀ k : ℕ, ∀ x ∈ box w h, dist g x q ≤ k → Walk g w h x q (dist g x q) from
    this _ p hp (le_refl _)
  intro k
  induction k with
  | zero =>
    intro x hx hk
    have he : x = q := by
      cases g <;> simp only [dist, gap, Ne, Prod.ext_iff] at * <;> omega
    subst x
    rw [show dist g q q = 0 by omega]
    exact .nil hq
  | succ k ih =>
    intro x hx hk
    by_cases he : x = q
    · subst x
      rw [show dist g q q = 0 by cases g <;> simp [dist, gap, Nat.add_comm]]
      exact .nil hq
    obtain ⟨u, hu, ha, hl⟩ := step_exists (g:=g) hx hq he
    have path := Walk.step hx ha (ih u hu (by omega))
    have bound := walk_lower path
    rwa [show dist g x q = dist g u q + 1 by omega]


end Grid
