import Verify6053.Negative

/-! Two-size path coefficients and the total contribution of the products
whose first path has order strictly above b and at most b+c. -/
namespace T1
open Spider6053.Negative

def path2 (C : Nat → Nat → Nat) (h k x y : Nat) : Nat :=
  pathCoeff C ⟨0,0,h,1,k,0,0,0⟩ x y 0

def cut (C : Nat → Nat → Nat) (b c h k x y : Nat) : Nat :=
  ((List.range (y+1)).map fun j =>
    ((List.range (x+1)).map fun i =>
      if b < h*i+k*j ∧ h*i+k*j ≤ b+c then
        path2 C h k i j * path2 C h k (x-i) (y-j)
      else 0).sum).sum

end T1
