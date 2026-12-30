import Verify6053.Negative
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

/-!
# The three-variable path recurrence
The closed multinomial is the denominator inverse. The four possible
numerator terms give its sum with the three shifts by one exponent.
-/
namespace Spider6053.Negative
private abbrev Seq := Nat → Nat → Nat → Nat

private def δ : Seq := fun x y z => if x=0 ∧ y=0 ∧ z=0 then 1 else 0
private def A (f : Seq) : Seq := fun x y z => if x=0 then 0 else f (x-1) y z
private def B (f : Seq) : Seq := fun x y z => if y=0 then 0 else f x (y-1) z
private def D (f : Seq) : Seq := fun x y z => if z=0 then 0 else f x y (z-1)
private def step (w : Witness) (f : Seq) : Seq := fun x y z =>
    (w.h-1)*A f x y z + (w.k-1)*B f x y z + (w.t-1)*D f x y z

set_option maxHeartbeats 1000000 in
private theorem H_step (w : Witness) :
    H Nat.choose w = δ + step w (H Nat.choose w) := by
  funext x y z
  cases x <;> cases y <;> cases z <;>
    simp only [Pi.add_apply, Nat.succ_ne_zero, zero_add, add_zero, ite_true, ite_false,
      and_false, and_true, false_and, true_and, Nat.succ_sub_one, Nat.choose_zero_right,
      Nat.choose_self, δ, step, A, B, D, H, Nat.add_succ, Nat.succ_add,
      Nat.choose_succ_succ, pow_succ] <;>
    first | rfl | ring

private theorem step_add (w : Witness) (f g : Seq) :
    step w (f+g) = step w f + step w g := by
  funext x y z
  simp only [step,A,B,D,Pi.add_apply]
  split_ifs <;> ring

private theorem SA (w : Witness) (f : Seq) :
    A (δ + step w f) = A δ + step w (A f) := by
  funext x y z
  cases x <;> simp [A,B,D,step]

private theorem SB (w : Witness) (f : Seq) :
    B (δ + step w f) = B δ + step w (B f) := by
  funext x y z
  cases y <;> simp [A,B,D,step]

private theorem SD (w : Witness) (f : Seq) :
    D (δ + step w f) = D δ + step w (D f) := by
  funext x y z
  cases z <;> simp [A,B,D,step]

theorem pathCoeff_step (w : Witness) (x y z : Nat) :
    pathCoeff Nat.choose w x y z =
      ((if x=0 ∧ y=0 ∧ z=0 then 1 else 0) + (if x=1 ∧ y=0 ∧ z=0 then 1 else 0) +
       (if x=0 ∧ y=1 ∧ z=0 then 1 else 0) + (if x=0 ∧ y=0 ∧ z=1 then 1 else 0)) +
      (w.h-1)*(if x=0 then 0 else pathCoeff Nat.choose w (x-1) y z) +
      (w.k-1)*(if y=0 then 0 else pathCoeff Nat.choose w x (y-1) z) +
      (w.t-1)*(if z=0 then 0 else pathCoeff Nat.choose w x y (z-1)) := by
  have aux : pathCoeff Nat.choose w = δ + A δ + B δ + D δ + step w (pathCoeff Nat.choose w) := by
    let f := H Nat.choose w
    change f + A f + B f + D f = δ + A δ + B δ + D δ + step w (f + A f + B f + D f)
    have hf : f = δ + step w f := H_step w
    conv => lhs; rw [hf, SA, SB, SD]
    rw [step_add,step_add,step_add]
    ac_rfl
  have ha : A δ x y z = (if x=1 ∧ y=0 ∧ z=0 then 1 else 0) := by cases x <;> simp [A,δ]
  have hb : B δ x y z = (if x=0 ∧ y=1 ∧ z=0 then 1 else 0) := by cases y <;> simp [B,δ]
  have hd : D δ x y z = (if x=0 ∧ y=0 ∧ z=1 then 1 else 0) := by cases z <;> simp [D,δ]
  conv => lhs; rw [aux]; simp only [Pi.add_apply,ha,hb,hd]
  simp only [δ,step,A,B,D,add_assoc]
end Spider6053.Negative
