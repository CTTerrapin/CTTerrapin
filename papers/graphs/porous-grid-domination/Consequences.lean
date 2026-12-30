import Bounds
import Walk
/-!
The decimals in the lower bounds are integers after multiplication by
10^10. A strict improvement implies strict improvement over the ceiling.
-/
namespace Grid
open Kind

theorem king_lower_fails (cert : Windows king 17 27 5)
    (n : ℕ) (hn : 218 ≤ n) :
    ∃ D, porous king n n D ∧ 233095033018 * D.card < 10000000000 * (n*n) := by
  obtain ⟨D,hd,hc⟩ := rectangle_bound cert (by decide) (by decide) n n (by omega) (by omega)
  refine ⟨D,hd,?_⟩
  have sub : 2*n+2*n-4+4=4*n := by omega
  nlinarith

theorem king_conjecture_fails (cert : Windows king 17 27 5)
    (n : ℕ) (hn : 198 ≤ n) :
    ∃ D, porous king n n D ∧ 23 * D.card < n*n := by
  obtain ⟨D,hd,hc⟩ := rectangle_bound cert (by decide) (by decide) n n (by omega) (by omega)
  refine ⟨D,hd,?_⟩
  by_cases he : n = 198
  · subst n
    omega
  have sub : 2*n+2*n-4+4=4*n := by omega
  have hx : 199 ≤ n := by omega
  nlinarith

theorem slant_lower_fails (cert : Windows slant 9 21 8)
    (n : ℕ) (hn : 415 ≤ n) :
    ∃ D, porous slant n n D ∧ 197344975348 * D.card < 10000000000 * (n*n) := by
  obtain ⟨D,hd,hc⟩ := rectangle_bound cert (by decide) (by decide) n n (by omega) (by omega)
  refine ⟨D,hd,?_⟩
  have sub : 2*n+2*n-4+4=4*n := by omega
  nlinarith

theorem slant_conjecture_fails (cert : Windows slant 9 21 8)
    (n : ℕ) (hn : 252 ≤ n) :
    ∃ D, porous slant n n D ∧ 19 * D.card < n*n := by
  obtain ⟨D,hd,hc⟩ := rectangle_bound cert (by decide) (by decide) n n (by omega) (by omega)
  refine ⟨D,hd,?_⟩
  by_cases he : n = 252
  · subst n
    omega
  have sub : 2*n+2*n-4+4=4*n := by omega
  have hx : 253 ≤ n := by omega
  nlinarith

end Grid
