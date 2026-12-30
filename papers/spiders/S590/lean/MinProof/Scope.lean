import MinProofExec
import Mathlib.Data.Nat.Choose.Basic

/-!
# Size of the domain and small control tests

These are independent cross-checks of the enumerator and the failure
case of an empty certificate. The minimum theorem does not use them.
-/
namespace MinProof

theorem domain_count :
    (List.range' 10 1161).foldl (fun t n => t + (domain n).length) 0 = 43751753 := by
  native_decide

example : domain 10 = [(3,3)] := by decide
example : orderCheck Nat.choose 10 [] = false := by decide
example : orderCheck Nat.choose 10 [⟨2,3,5,0⟩] = true := by decide
example : check #[] = false := by native_decide

end MinProof
