import MinProofExec

/-!
# Closed execution of the complete sieve
This is the only computer-assisted evaluation in the minimum order proof.
-/
namespace MinProof

theorem checked : check hints = true := by native_decide

end MinProof
