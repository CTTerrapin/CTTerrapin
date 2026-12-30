import Windows
import Consequences

/-!
C. T. Terrapin. The two rectangular bounds and four unconditional strict
inequalities. All inequalities use exact integers after clearing denominators.
-/
namespace Grid
open Kind

theorem king_rect (w h : ℕ) (hw : 35 ≤ w) (hh : 35 ≤ h) :
    ∃ D, porous king w h D ∧ 81 * D.card ≤ 3*(w*h) + (2*w+2*h-4)*26 :=
  rectangle_bound kingWindows (by decide) (by decide) w h hw hh

theorem slant_rect (w h : ℕ) (hw : 19 ≤ w) (hh : 19 ≤ h) :
    ∃ D, porous slant w h D ∧ 63 * D.card ≤ 3*(w*h) + (2*w+2*h-4)*20 :=
  rectangle_bound slantWindows (by decide) (by decide) w h hw hh

theorem against_conjecture_3_4 (n : ℕ) (hn : 198 ≤ n) :
    ∃ D, porous king n n D ∧ 23 * D.card < n*n :=
  king_conjecture_fails kingWindows n hn

theorem against_theorem_3_1 (n : ℕ) (hn : 218 ≤ n) :
    ∃ D, porous king n n D ∧ 233095033018 * D.card < 10000000000 * (n*n) :=
  king_lower_fails kingWindows n hn

theorem against_theorem_3_5 (n : ℕ) (hn : 415 ≤ n) :
    ∃ D, porous slant n n D ∧ 197344975348 * D.card < 10000000000 * (n*n) :=
  slant_lower_fails slantWindows n hn

-- Numbering in the 2020 published chapter.
theorem against_conjecture_3_7 (n : ℕ) (hn : 252 ≤ n) :
    ∃ D, porous slant n n D ∧ 19 * D.card < n*n :=
  slant_conjecture_fails slantWindows n hn

#print axioms against_conjecture_3_7
#print axioms walk_lower
#print axioms walk_exact
#print axioms rectangle_bound
#print axioms king_rect
#print axioms slant_rect
#print axioms against_conjecture_3_4
#print axioms against_theorem_3_1
#print axioms against_theorem_3_5

end Grid
