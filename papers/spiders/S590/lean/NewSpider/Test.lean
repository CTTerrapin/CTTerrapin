import NewSpider.Bound
import NewSpider.OneSearch
import MinProof.Graph
import NewSpider.OneCosts

/-! # The exact one-colour certificate, with arbitrary lattice spacing -/
namespace NewSpider.Scores
open G45 DP

theorem choose_eq : choose = Nat.choose := MinProof.binom_pascal _ _

theorem mass_score (X Y : List ℕ) (s : Bool) (d : ℕ) (c : ℚ) :
    mass Y (fun U V => c * score X Y s d U V) = c * splitMass X Y (fee s d) := by
  rw [mass,splitMass,mass,← List.sum_map_mul_left]
  simp only [score,flow,splitMass,mass,mul_div_assoc]

variable {xs : Blocks} {Y : List ℕ} {p : Params}

theorem Node.row (n : Node xs Y p) (U V : List ℕ) (hy : (U++V).Perm Y)
    (a : Row) (ha : a.size = p.E+1) :
    half p.m U.length (2*scale*score (fixed xs) Y p.single p.d U V) +
      (DP.get a (ex (shift p) U):ℚ) ≤
    (DP.get (addRow p (picks Nat.choose 593 xs) U.length a) (ex (shift p) U) : ℚ) := by
  by_cases hh : 2*U.length > p.m
  · simp [addRow,hh,half,show ¬ 2*U.length < p.m by omega,show 2*U.length ≠ p.m by omega]
  let m : ℕ := if 2*U.length = p.m then 1 else 2
  have he : half p.m U.length (2*scale*score (fixed xs) Y p.single p.d U V) =
      (m:ℚ)*scale*score (fixed xs) Y p.single p.d U V := by
    dsimp only [m,half]
    split_ifs <;> first | omega | (push_cast; ring1)
  rw [addRow,if_neg hh,he,add_comm]
  exact le_trans (add_le_add_left (n.total hy m) _)
    (push_all_le n.hs (n.prefix hy).2 _ _ _ a ha)

theorem test_sound {d m cap step : ℕ} {s : Bool} (hd : 0 < d) (hs : 0 < step)
    (hm : Y.length = m) (hw : (fixed xs ++ Y).sum = order s)
    (dx : ∀ x ∈ Y, ∃ u, x = d + step*u)
    (h : test Nat.choose s step xs d m cap = true) :
    (scale:ℚ) * splitMass (fixed xs) Y (fee s d) ≤ (cap:ℚ) := by
  let p := params Nat.choose s xs d m step
  have n : Node xs Y p := make_node hd hs hm hw dx
  have ht : mass Y (fun U V => 2*(scale:ℚ) * score (fixed xs) Y s d U V) ≤
      ((2*cap:ℕ):ℚ) := by
    apply DP.verify_sound (σ := shift p) good_project hm n.he _
      _ _ _ _ (show verify project (addRow p (picks Nat.choose 593 xs))
        (first p) m p.E (2*cap) = true from h)
    · intro U V hy
      rw [score_symm _ _ _ _ hw U V hy]
    · intro h a ha
      rw [add_size,ha]
    · intro U V hy h'
      exact mul_eq_zero_of_right _ (n.early _ _ hy h')
    · intro U V hy _ _ a ha
      exact n.row U V hy a ha
  rw [mass_score,Nat.cast_mul,Nat.cast_ofNat,mul_assoc] at ht
  exact (mul_le_mul_iff_of_pos_left (by norm_num : (0:ℚ)<2)).mp ht

theorem single_sound : OneSearch.Sound (test choose true 1) := by
  rw [choose_eq]
  intro xs d m cap Y hd hm hy hw hx h
  have ht := test_sound (s := true) (by omega : 0 < d) (by decide : 0 < 1) hm hw
    (fun x h' => ⟨x-d, by have := hy x h';omega⟩) h
  have hq := S590.One.symmetric_Q _ hw
  rw [mass_append] at hq
  have he : fee true d =
      (fun I _J U _V : List ℕ => if (I++U).sum = 577 ∨ (I++U).sum = 578 ∨
        (I++U).sum = 591 ∨ (I++U).sum = 592 then (1:ℚ) else 0) := by
    funext I J U V
    simp [fee,targets]
  rw [he,hq] at ht
  linarith only [ht]

end NewSpider.Scores
