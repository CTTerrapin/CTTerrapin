import MinProofExec

/-!
# Correctness of the table calculation

The lemmas hold for any binomial function. We plug in a verified Pascal
table only in the final step. Array entries outside the allocated range
are irrelevant, and the proofs below justify every queried index.
-/
namespace MinProof
open T1

private theorem accumulate {α : Type} {d : Nat} {f : Array Nat → α → Array Nat}
    {g : α → Nat}
    (step : ∀ a i, d < a.size → d < (f a i).size ∧
      value (f a i) d = value a d + g i)
    (l : List α) (a : Array Nat) (ha : d < a.size) :
    d < (l.foldl f a).size ∧
      value (l.foldl f a) d = value a d + (l.map g).sum := by
  induction l generalizing a with
  | nil => simp [ha]
  | cons i l ih =>
    obtain ⟨hs, hv⟩ := step a i ha
    obtain ⟨hs', hv'⟩ := ih (f a i) hs
    exact ⟨hs', by rw [List.foldl_cons, hv', hv, Nat.add_assoc]; rfl⟩

private def term (C : Binom) (w : Proposal) (d j i : Nat) : Nat :=
  if w.h*i+w.k*j = d then prod C w i j else 0

private theorem row_ok (C : Binom) (w : Proposal) (d : Nat) (a : Array Nat)
    (j : Nat) (ha : d < a.size) :
    d < (row C w a j).size ∧
    value (row C w a j) d =
      value a d + ((List.range (w.x+1)).map (term C w d j)).sum := by
  unfold row
  apply accumulate _ _ _ ha
  intro u i hu
  refine ⟨by simpa using hu, ?_⟩
  simp only [value, Array.getElem?_modify, Array.getElem?_eq_getElem hu, term]
  split <;> simp

private theorem weights_ok (C : Binom) (w : Proposal) {n d : Nat} (hd : d ≤ n) :
    value (weights C n w) d =
      ((List.range (w.y+1)).map fun j =>
        ((List.range (w.x+1)).map (term C w d j)).sum).sum := by
  have h : d < (Array.replicate (n+1) (0:Nat)).size := by rw [Array.size_replicate]; omega
  have hw := (accumulate (row_ok C w d) (List.range (w.y+1)) _ h).2
  simpa only [weights, value, Array.getElem?_eq_getElem h, Array.getElem_replicate,
    Option.getD_some, Nat.zero_add] using hw

private theorem cumulative_size (a : Array Nat) (n : Nat) :
    (cumulative a n).size = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [cumulative, Array.size_push, ih]

private theorem cumulative_stable (a : Array Nat) {d n : Nat} (h : d ≤ n) :
    value (cumulative a n) d = value (cumulative a d) d := by
  induction n with
  | zero => have : d = 0 := by omega
            subst d; rfl
  | succ n ih =>
    by_cases e : d = n+1
    · subst d; rfl
    · rw [← ih (by omega)]
      simp only [cumulative, value, Array.getElem?_push, cumulative_size, if_neg e]

private theorem cumulative_succ (a : Array Nat) {d n : Nat} (hd : d+1 ≤ n) :
    value (cumulative a n) (d+1) = value (cumulative a n) d + value a (d+1) := by
  rw [cumulative_stable a hd, cumulative_stable a (show d ≤ n by omega)]
  simp only [cumulative, value, Array.getElem?_push, cumulative_size, if_true, Option.getD_some]

private theorem cumulative_zero (a : Array Nat) (n : Nat) :
    value (cumulative a n) 0 = 0 := by
  rw [cumulative_stable a (Nat.zero_le n)]
  rfl

private theorem sum_add_map {α : Type} (l : List α) (f g h : α → Nat)
    (e : ∀ i, f i = g i + h i) :
    (l.map f).sum = (l.map g).sum + (l.map h).sum := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.map_cons, List.sum_cons, ih, e]; omega

private theorem cut_succ (C : Binom) (w : Proposal) {b c n : Nat} (hn : b+c+1 ≤ n) :
    cut C b (c+1) w.h w.k w.x w.y =
    cut C b c w.h w.k w.x w.y + value (weights C n w) (b+c+1) := by
  rw [weights_ok C w hn]
  unfold cut
  apply sum_add_map
  intro j
  apply sum_add_map
  intro i
  unfold term prod
  split <;> split <;> split <;> omega

/-- The two endpoints of a cut are included with the correct convention:
the lower endpoint is excluded and the upper endpoint is included. -/
theorem cut_correct (C : Binom) (w : Proposal) {b c n : Nat} (hn : b+c ≤ n) :
    value (cumulative (weights C n w) n) (b+c) =
      cut C b c w.h w.k w.x w.y + value (cumulative (weights C n w) n) b := by
  induction c with
  | zero =>
    have h (d : Nat) : ¬ (b < d ∧ d ≤ b) := by omega
    have hz (l : List Nat) : (l.map fun _ => (0:Nat)).sum = 0 := by
      induction l <;> simp_all
    simp [cut, h, hz]
  | succ c ih =>
    rw [← Nat.add_assoc, cumulative_succ (d:=b+c) _ hn, cut_succ C w (b:=b) (c:=c) hn, ih (by omega)]
    omega

theorem keep_correct (C : Binom) (w : Proposal) {b c n : Nat} (hn : b+c ≤ n)
    (hle : cut C b c w.h w.k w.x w.y ≤
      path2 C w.h w.k w.x w.y + cut C 0 c w.h w.k w.x w.y) :
    keep (path2 C w.h w.k w.x w.y) (cumulative (weights C n w) n) (b,c) = true := by
  have hz := cut_correct C w (show 0+c ≤ n by omega)
  rw [Nat.zero_add, cumulative_zero, Nat.add_zero] at hz
  unfold keep
  apply decide_eq_true
  change value _ (b+c) ≤ _ + value _ b
  rw [cut_correct C w hn]
  exact Nat.add_le_add_right (by simpa only [hz] using hle) _

end MinProof
