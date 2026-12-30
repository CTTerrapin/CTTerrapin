import Census277.Defs

/-! # All sorted triples through order 277
At each order n we enumerate increasing c, then increasing b.
The accompanying text file gives only proposed part sizes and multiplicities.
Each certificate has to match the independently generated order and pass an
exact coefficient test. There are no stored signs in this input.
-/
namespace T1
open Spider6053.Negative
abbrev Triple := Nat × Nat × Nat

def eleven : List Triple :=
  [(5,3,2), (6,4,2), (8,6,2), (9,7,2), (12,4,2), (8,5,3), (14,9,5),
   (193,21,2), (232,36,2), (235,36,2), (238,36,2)]

/-- Packed, little-endian base-256 fields h,k,x,y. A malformed row fails
the size check. Any parsing error that alters a proposed witness is harmless
to soundness since validity and strict negativity must be re-established. -/
def hints (s : String) : List Nat :=
  (s.trim.splitOn "\n").map fun t => (t.trim.toNat?).getD 0

def strict (C : Nat → Nat → Nat) (a b c h k x y : Nat) : Prop :=
  2 ≤ h ∧ h < k ∧ h*x+k*y = a+b+c+1 ∧
    path2 C h k x y + cut C 0 c h k x y < cut C b c h k x y

instance (C : Nat → Nat → Nat) (a b c h k x y : Nat) :
    Decidable (strict C a b c h k x y) := by unfold strict; infer_instance

def test (C : Nat → Nat → Nat) (t : Triple) (w : Nat) : Bool :=
  decide (strict C t.1 t.2.1 t.2.2 (w%256) (w/256%256) (w/65536%256) (w/16777216))

def audit (ts : List Triple) (ws : List Nat) : Bool :=
  let C := binom (pascal 138 138)
  ts.length == ws.length && (ts.zip ws).all fun p => test C p.1 p.2

def certificate : String := include_str "Census277/witnesses.txt"

end T1
