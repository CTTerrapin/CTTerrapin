import NewSpiderExec.HullCore
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Soundness of the integer upper envelope

Every edge of the stack, extended to a line, dominates the entire prefix.
On insertion the popped interval is controlled by the chord to the new
point. This invariant also certifies vertices removed on earlier steps.
-/
namespace NewSpider
namespace Hull

structure Line where
  a : ℚ
  b : ℚ

def Line.atN (f : Line) (x : Nat) : ℚ := f.a + f.b*x

def P (p : Array Nat) (x : Nat) : ℚ := ordinate p x

def chord (p : Array Nat) (x y : Nat) : Line :=
  ⟨(P p x * y - P p y * x) / ((y:ℚ)-x),
   (P p y - P p x) / ((y:ℚ)-x)⟩

variable {p : Array Nat} {x y z i t : Nat}

theorem qpos (h : x < y) : (0:ℚ) < (y:ℚ) - x :=
  sub_pos.mpr (by exact_mod_cast h)

theorem chord_eq (p : Array Nat) (h : x < y) (i : Nat) :
    (chord p x y).atN i * ((y:ℚ)-x) =
    P p x * ((y:ℚ)-i) + P p y * ((i:ℚ)-x) := by
  simp only [Line.atN, chord]
  field_simp [(qpos h).ne']
  ring

theorem chord_left (p : Array Nat) (h : x < y) :
    (chord p x y).atN x = P p x := by
  apply mul_right_cancel₀ (qpos h).ne'
  rw [chord_eq p h]
  ring

theorem chord_right (p : Array Nat) (h : x < y) :
    (chord p x y).atN y = P p y := by
  apply mul_right_cancel₀ (qpos h).ne'
  rw [chord_eq p h]
  ring

theorem blend (f g : Line) (x y i : Nat) :
    ((y:ℚ)-x) * (g.atN i - f.atN i) =
      ((y:ℚ)-i) * (g.atN x - f.atN x) + ((i:ℚ)-x) * (g.atN y - f.atN y) := by
  unfold Line.atN
  ring

theorem between {f g : Line} (h : x < y) (hx : f.atN x ≤ g.atN x)
    (hy : f.atN y ≤ g.atN y) (hi : x ≤ i) (hj : i ≤ y) : f.atN i ≤ g.atN i := by
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (qpos h)
  rw [blend]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hj)) (sub_nonneg.mpr hx))
    (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hi)) (sub_nonneg.mpr hy))

theorem before {f g : Line} (h : x < y) (hx : f.atN x ≤ g.atN x)
    (hy : g.atN y ≤ f.atN y) (hi : i ≤ x) : f.atN i ≤ g.atN i := by
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (qpos h)
  rw [blend]
  exact add_nonneg
    (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hi.trans h.le)) (sub_nonneg.mpr hx))
    (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hi)) (sub_nonpos.mpr hy))

theorem after {f g : Line} (h : x < y) (hx : g.atN x ≤ f.atN x)
    (hy : f.atN y ≤ g.atN y) (hi : y ≤ i) : f.atN i ≤ g.atN i := by
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (qpos h)
  rw [blend]
  exact add_nonneg
    (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hi)) (sub_nonpos.mpr hx))
    (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast h.le.trans hi)) (sub_nonneg.mpr hy))

theorem above_middle (hxy : x < y) (hyz : y < z) (hk : ¬ corner p x y z = true) :
    P p y ≤ (chord p x z).atN y := by
  simp only [corner, decide_eq_true_eq, not_lt] at hk
  apply (mul_le_mul_right (qpos (hxy.trans hyz))).mp
  rw [chord_eq p (hxy.trans hyz)]
  have h : (P p y * ((z-x : Nat):ℚ)) ≤
      P p x * ((z-y : Nat):ℚ) + P p z * ((y-x : Nat):ℚ) := by
    unfold P
    exact_mod_cast hk
  simpa only [Nat.cast_sub (hxy.trans hyz).le, Nat.cast_sub hyz.le, Nat.cast_sub hxy.le] using h

theorem above_next (hxy : x < y) (hyz : y < z) (hk : corner p x y z = true) :
    P p z ≤ (chord p x y).atN z := by
  simp only [corner, decide_eq_true_eq] at hk
  apply (mul_le_mul_right (qpos hxy)).mp
  rw [chord_eq p hxy]
  have h : P p x * ((z-y : Nat):ℚ) + P p z * ((y-x : Nat):ℚ) <
      P p y * ((z-x : Nat):ℚ) := by
    unfold P
    exact_mod_cast hk
  rw [Nat.cast_sub (hxy.trans hyz).le, Nat.cast_sub hyz.le, Nat.cast_sub hxy.le] at h
  linarith only [h]

/-- Every edge extends to a supporting affine line for every point in
the entire processed prefix, including points no longer on the stack. -/
inductive Good (p : Array Nat) (t : Nat) : List Nat → Prop
  | base : Good p t [0]
  | step {x y xs} (lt : x < y)
      (major : ∀ i, i ≤ t → P p i ≤ (chord p x y).atN i)
      (tail : Good p t (x::xs)) : Good p t (y::x::xs)

theorem Good.shrink {xs : List Nat} (hg : Good p y xs) (h : x ≤ y) : Good p x xs := by
  induction hg with
  | base => exact .base
  | step lt major _ ih => exact .step lt (fun i hi => major i (hi.trans h)) ih

/-- Once the new chord dominates the whole prefix, every retained edge
also dominates the new interval: it lies above that chord to the right. -/
theorem Good.extend {xs : List Nat} (hg : Good p y xs) (hyz : y < z)
    (hb : ∀ u, xs.head? = some u → u ≤ y)
    (hm : ∀ i, i ≤ z → P p i ≤ (chord p y z).atN i) : Good p z xs := by
  induction hg with
  | base => exact .base
  | @step x v xs hxv major _ ih =>
    have hx := hxv.trans_le (hb v rfl)
    refine .step hxv ?_ (ih (by simpa using hx.le))
    intro i hi
    by_cases h : i ≤ y
    · exact major i h
    · apply (hm i hi).trans
      apply after hx _ _ (Nat.le_of_not_ge h)
      · rw [chord_left p hxv]
        exact hm x (hx.trans hyz).le
      · rw [chord_left p hyz]
        exact major y le_rfl

theorem insert_head (p : Array Nat) (z : Nat) (xs : List Nat) :
    (insert p z xs).head? = some z := by
  induction xs with
  | nil => rfl
  | cons y xs ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      rw [insert]
      split
      · rfl
      · exact ih

theorem insert_good {xs : List Nat} (hg : Good p y (y::xs)) (hyz : y < z)
    (hm : ∀ i, y ≤ i → i ≤ z → P p i ≤ (chord p y z).atN i) :
    Good p z (insert p z (y::xs)) := by
  induction xs generalizing y with
  | nil =>
    cases hg
    exact .step hyz (fun i hi => hm i (Nat.zero_le i) hi) .base
  | cons x xs ih =>
    have hg' := hg
    cases hg with
    | step hxy major tail =>
      rw [insert]
      split
      · rename_i hk
        have ha : ∀ i, i ≤ z → P p i ≤ (chord p y z).atN i := by
          intro i hi
          by_cases h : i ≤ y
          · apply (major i h).trans
            apply before hyz _ _ h
            · rw [chord_right p hxy, chord_left p hyz]
            · rw [chord_right p hyz]
              exact above_next hxy hyz hk
          · exact hm i (Nat.le_of_not_ge h) hi
        exact .step hyz ha (hg'.extend hyz (by simp) ha)
      · rename_i hk
        have hxz := hxy.trans hyz
        have mid := above_middle hxy hyz hk
        apply ih (tail.shrink hxy.le) hxz
        intro i hxi hiz
        by_cases h : i ≤ y
        · apply (major i h).trans
          apply between hxy _ _ hxi h
          · rw [chord_left p hxy, chord_left p hxz]
          · rw [chord_right p hxy]
            exact mid
        · have hyi := Nat.le_of_not_ge h
          apply (hm i hyi hiz).trans
          apply between hyz _ _ hyi hiz
          · rw [chord_left p hyz]
            exact mid
          · rw [chord_right p hyz, chord_right p hxz]

/-- Size-indexed invariant, allowing the initially empty stack. -/
def Ready (p : Array Nat) (n : Nat) (xs : List Nat) : Prop :=
  match n with
  | 0 => xs = []
  | t+1 => xs.head? = some t ∧ Good p t xs

theorem Ready.next {n : Nat} {xs : List Nat} (hr : Ready p n xs) :
    Ready p (n+1) (insert p n xs) := by
  refine ⟨insert_head _ _ _, ?_⟩
  cases n with
  | zero =>
    have : xs = [] := hr
    subst xs; exact .base
  | succ y =>
    obtain ⟨hh,hg⟩ := hr
    obtain ⟨ys, rfl⟩ := List.head?_eq_some_iff.mp hh
    apply insert_good hg (Nat.lt_succ_self _)
    intro i hi hj
    rcases (show i = y ∨ i = y+1 by omega) with rfl|rfl
    · rw [chord_left p (Nat.lt_succ_self _)]
    · rw [chord_right p (Nat.lt_succ_self _)]

theorem ceil_bound (a d : Nat) (hd : 0 < d) : a ≤ d * ((a+d-1)/d) := by
  have h := Nat.mod_add_div (a+d-1) d
  have r := Nat.mod_lt (a+d-1) hd
  omega

/-- Evaluation at the rational abscissa w/h without any division in the
line inequality. Both numerator weights are nonnegative. -/
theorem interpolate_bound {h w : Nat} (hh : 0 < h) (hxy : x < y)
    (hx : x*h ≤ w) (hy : w ≤ y*h) :
    (h:ℚ) * (chord p x y).a + (chord p x y).b * w ≤
    (h:ℚ) * (interpolate p h w x y : ℚ) := by
  have hnat : ordinate p x * (y*h-w) + ordinate p y * (w-x*h) ≤
      ((y-x)*h)*interpolate p h w x y :=
    ceil_bound _ _ (Nat.mul_pos (Nat.sub_pos_of_lt hxy) hh)
  have hq : P p x * ((y*h-w:Nat):ℚ) + P p y * ((w-x*h:Nat):ℚ) ≤
      (((y-x:Nat):ℚ)*h)*(interpolate p h w x y:ℚ) := by
    unfold P
    exact_mod_cast hnat
  rw [Nat.cast_sub hy, Nat.cast_sub hx, Nat.cast_sub hxy.le, Nat.cast_mul, Nat.cast_mul] at hq
  apply (mul_le_mul_right (qpos hxy)).mp
  calc
    _ = P p x * ((y:ℚ)*h-w) + P p y * ((w:ℚ)-x*h) := by
      simp only [chord]
      field_simp [(qpos hxy).ne']
      ring
    _ ≤ _ := hq
    _ = _ := by ring

theorem exists_upper (p : Array Nat) (t : Nat) :
    ∃ B : ℚ, 0 ≤ B ∧ ∀ i, i ≤ t → P p i ≤ B := by
  induction t with
  | zero =>
    exact ⟨P p 0, Nat.cast_nonneg _, fun i hi => by rw [Nat.eq_zero_of_le_zero hi]⟩
  | succ t ih =>
    obtain ⟨B,hB,h⟩ := ih
    refine ⟨max B (P p (t+1)), hB.trans (le_max_left _ _), ?_⟩
    intro i hi
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact le_max_right _ _
    · exact (h i (by omega)).trans (le_max_left _ _)

def Support (p : Array Nat) (h t w v : Nat) : Prop :=
  ∃ f : Line, (∀ i, i ≤ t → P p i ≤ f.atN i) ∧
    (h:ℚ)*f.a + f.b*w ≤ (h:ℚ)*v

theorem zero_support (p : Array Nat) (h t : Nat) :
    Support p h t 0 (ordinate p 0) := by
  obtain ⟨B,hB,hp⟩ := exists_upper p t
  refine ⟨⟨P p 0, B⟩, ?_, by simp [P]⟩
  intro i hi
  simp only [Line.atN]
  by_cases h : i = 0
  · simp [h]
  · have hi' : (1:ℚ) ≤ i := by exact_mod_cast (show 1 ≤ i by omega)
    have hz : 0 ≤ P p 0 := Nat.cast_nonneg _
    exact (hp i hi).trans ((le_mul_of_one_le_right hB hi').trans (le_add_of_nonneg_left hz))

theorem query_bound {h w : Nat} {xs : List Nat}
    (hh : 0 < h) (hg : Good p t (y::xs)) (hy : w ≤ y*h) :
    Support p h t w (query p h w (y::xs)) := by
  induction xs generalizing y with
  | nil =>
    cases hg
    rw [Nat.zero_mul] at hy
    have := Nat.eq_zero_of_le_zero hy
    subst w
    exact zero_support p h t
  | cons x xs ih =>
    cases hg with
    | step hxy major tail =>
      rw [query]
      split
      · rename_i hx
        exact ⟨chord p x y, major, interpolate_bound hh hxy hx hy⟩
      · rename_i hx
        exact ih tail (by omega)

theorem loop_size (p : Array Nat) (h n : Nat) (xs : List Nat) (out : Array Nat) :
    (loop p h n xs out).size = out.size + n := by
  induction n generalizing xs out with
  | zero => rfl
  | succ n ih => rw [loop, ih, Array.size_push]; omega

/-- All entries emitted by the row builder satisfy the support property. -/
theorem loop_bound {h : Nat} (hh : 0 < h) (n : Nat) (xs : List Nat) (out : Array Nat)
    (hr : Ready p out.size xs)
    (ho : ∀ i, i < out.size → Support p h i ((h-1)*i) (ordinate out i)) :
    ∀ i, i < (loop p h n xs out).size →
      Support p h i ((h-1)*i) (ordinate (loop p h n xs out) i) := by
  induction n generalizing xs out with
  | zero => exact ho
  | succ n ih =>
    rw [loop]
    apply ih
    · rw [Array.size_push]
      exact hr.next
    intro i hi
    rw [Array.size_push] at hi
    by_cases hio : i = out.size
    · subst i
      simp only [ordinate, Array.getElem?_push, if_true, Option.getD_some]
      obtain ⟨hhead, hg⟩ := hr.next
      obtain ⟨ys, he⟩ := List.head?_eq_some_iff.mp hhead
      rw [he] at hg ⊢
      apply query_bound hh hg
      rw [Nat.mul_comm out.size]
      exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    · simp only [ordinate, Array.getElem?_push, if_neg hio]
      exact ho i (by omega)

end Hull
open Hull

theorem project_size (h : Nat) (prev : Array Nat) :
    (project h prev).size = prev.size := by
  unfold project
  split
  · exact Array.size_replicate
  · rw [loop_size]; exact Nat.zero_add _

theorem project_bound {h t : Nat} (hh : 0 < h) (p : Array Nat) (ht : t < p.size) :
    ∃ a b : ℚ, (∀ i : Nat, i ≤ t → (p[i]?.getD 0 : ℚ) ≤ a + b * (i:ℚ)) ∧
      h*a + b*((h:ℚ)-1)*t ≤ (h:ℚ) * ((project h p)[t]?.getD 0 : ℚ) := by
  have hs : Support p h t ((h-1)*t) (ordinate (project h p) t) := by
    have hp : t < (project h p).size := by rw [project_size]; exact ht
    unfold project at hp ⊢
    split
    · rename_i h1
      have e : h-1 = 0 := by omega
      rw [e, Nat.zero_mul]
      rw [ordinate, Array.getElem?_eq_getElem (show t < (Array.replicate p.size
        (ordinate p 0)).size by rw [Array.size_replicate]; exact ht),
        Array.getElem_replicate, Option.getD_some]
      exact zero_support p h t
    · rename_i h1
      rw [if_neg h1] at hp
      exact loop_bound hh _ _ _ (by rfl)
        (fun i hi => by exact absurd hi (Nat.not_lt_zero i)) t hp
  obtain ⟨f,hf,hv⟩ := hs
  refine ⟨f.a, f.b, hf, ?_⟩
  rw [Nat.cast_mul, Nat.cast_sub hh, Nat.cast_one, ← mul_assoc] at hv
  exact hv

end NewSpider
