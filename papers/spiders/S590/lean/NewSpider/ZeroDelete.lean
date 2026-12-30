import NewSpider.ZeroBase
import NewSpider.TwoWindow

/-!
# Deleting a three in the unknown list

The debit depends only on threes among the unknown labels Y. No
restriction is made on fixed threes in X. The cut probability,
multiplied by the fraction of hidden threes in its prefix, counts a
distinguished hidden three that can be deleted. The shortened window
is controlled by the same bound as for two singletons.
-/
namespace NewSpider.Zero
open G45

def debit (I _J U _V : List ℕ) : ℚ :=
  if target (I.sum+U.sum) then (U.count 3:ℚ)/((I.length:ℚ)+U.length) else 0

private def leftCost (X : List ℕ) (n : ℕ) (U : List ℕ) : ℚ :=
  ((cuts X).map fun q =>
    (if target (q.1.sum + U.sum) then (1:ℚ) else 0) /
      ((n-1).choose (q.1.length+(U.length-1)) : ℚ)).sum

private def deleted (X : List ℕ) (n d : ℕ) (U _V : List ℕ) : ℚ :=
  if d = 3 then leftCost X n (d::U) else 0

private theorem deleteTerm (n i u : ℕ) (x : ℚ) (hu : 0 < u) (hn : i+u ≤ n) :
    (n:ℚ) * ((x/((i:ℚ)+u)) / (n.choose (i+u) : ℚ)) =
      x * (1 / ((n-1).choose (i+(u-1)) : ℚ)) := by
  have hh := Nat.succ_mul_choose_eq (n-1) (i+(u-1))
  rw [show (n-1).succ = n by omega,show (i+(u-1)).succ = i+u by omega] at hh
  have he : (n:ℚ)*((n-1).choose (i+(u-1)) : ℚ) =
      (n.choose (i+u) : ℚ)*((i:ℚ)+u) := by exact_mod_cast hh
  have h₁ : (0:ℚ) < (n.choose (i+u) : ℚ) := by exact_mod_cast Nat.choose_pos hn
  have h₂ : (0:ℚ) < ((n-1).choose (i+(u-1)) : ℚ) := by
    exact_mod_cast Nat.choose_pos (show i+(u-1) ≤ n-1 by omega)
  have h₃ : (0:ℚ) < (i:ℚ)+u := by positivity
  field_simp
  rw [mul_right_comm (n:ℚ),he]
  ring

private theorem deleteRow (X Y U V : List ℕ) (h : (U,V) ∈ cuts Y) :
    ((X.length+Y.length:ℕ):ℚ) * ((cuts X).map (fun q =>
      debit q.1 q.2 U V / ((X.length+Y.length).choose (q.1.length+U.length) : ℚ))).sum =
      pick U (fun d W => deleted X (X.length+Y.length) d W V) := by
  let c := leftCost X (X.length + Y.length) U
  have hh (d : ℕ) (W : List ℕ) (he : (d::W).Perm U) :
      deleted X (X.length+Y.length) d W V = (if d=3 then 1 else 0) * c := by
    simp only [deleted,c,leftCost,he.sum_eq,he.length_eq,ite_mul,one_mul,zero_mul]
  rw [pick_congr _ _ _ hh,pick_mul_right,pick_count]
  unfold c leftCost
  rw [← List.sum_map_mul_left,← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro q hq
  unfold debit
  by_cases hu : U = []
  · simp [hu]
  have hx := (cuts_perm hq).length_eq
  have hy := (cuts_perm h).length_eq
  rw [List.length_append] at hx hy
  dsimp only at hy
  split
  · exact deleteTerm _ _ _ _ (List.length_pos_of_ne_nil hu) (by omega)
  · simp

theorem delete_three (X Y : List ℕ) :
    ((X.length+Y.length:ℕ):ℚ) * splitMass X Y debit =
      pick Y (fun d L => if d = 3 then
        mass (X++L) (fun U _ => if target (U.sum+3) then 1 else 0) else 0) := by
  rw [splitMass_eq,← List.sum_map_mul_left]
  refine Eq.trans ?_ ((pick_cut Y (deleted X (X.length+Y.length))).symm.trans ?_)
  · apply congrArg List.sum
    apply List.map_congr_left
    intro p hp
    exact deleteRow X Y p.1 p.2 hp
  apply pick_congr
  intro d L hp
  have hh := hp.length_eq
  rw [List.length_cons] at hh
  by_cases hd : d = 3
  · subst d
    rw [if_pos rfl,mass_append,splitMass_eq]
    simp only [deleted,if_true,leftCost,List.length_cons,Nat.add_sub_cancel,List.sum_cons,
      List.sum_append,show X.length + Y.length - 1 = X.length + L.length by omega]
    simp only [Nat.add_comm 3, Nat.add_assoc]
  · simp [deleted,hd]

theorem hits_three (M : List ℕ) (hM : ∀ d ∈ M, 2 ≤ d) (b : ℕ) :
    hits M b 2 ≤ 1 + (M.count 2:ℚ) / M.length := by
  refine (hits_le M hM b 2 (by decide)).trans (le_of_eq ?_)
  rw [← map_count]
  apply congrArg (fun x : ℚ => 1 + x / M.length)
  apply congrArg List.sum
  apply List.map_congr_left
  intro d hd
  have := hM d hd
  unfold small
  split_ifs <;> first | rfl | omega

private theorem shifted (M : List ℕ) (hM : ∀ d ∈ M, 2 ≤ d) :
    mass M (fun U _ => if target (U.sum+3) then 1 else 0) ≤
      2 * (1 + (M.count 2:ℚ) / M.length) := by
  rw [two_mul]
  refine le_trans ?_ (add_le_add (hits_three M hM 574) (hits_three M hM 588))
  rw [hits,hits,← mass_add]
  apply mass_le
  intro U V _
  unfold target
  split_ifs <;> first | omega | norm_num

theorem debit_bound (X Y : List ℕ) (hs : ∀ d ∈ X++Y, 2 ≤ d)
    (hl : 2 ≤ (X++Y).length) :
    splitMass X Y debit ≤
      (Y.count 3:ℚ) * (2 * (1 + ((X++Y).count 2:ℚ) / (((X++Y).length:ℚ)-1))) /
        (X++Y).length := by
  have hh : (0:ℚ) < (X++Y).length := by
    exact_mod_cast (show 0 < (X++Y).length by omega)
  rw [le_div_iff₀ hh,mul_comm, List.length_append,delete_three,← pick_count,← pick_mul_right]
  apply pick_le
  intro d L hp
  by_cases hd : d = 3
  · subst d
    rw [if_pos rfl,if_pos rfl,one_mul]
    have hh' := hp.length_eq
    rw [List.length_cons] at hh'
    have hs' : ∀ d ∈ X ++ L, 2 ≤ d := by
      intro a ha
      apply hs
      rcases List.mem_append.mp ha with h | h
      · exact List.mem_append.mpr (Or.inl h)
      · exact List.mem_append.mpr (Or.inr (hp.mem_iff.mp (List.mem_cons_of_mem _ h)))
    have hc : (X++Y).count 2 = (X++L).count 2 := by
      rw [List.count_append,← hp.count_eq, List.count_append]
      simp
    rw [hc,← hh',Nat.cast_add,Nat.cast_add,Nat.cast_one,← add_assoc,add_sub_cancel_right,
      ← Nat.cast_add,← List.length_append]
    exact shifted (X++L) hs'
  · simp [hd]

end NewSpider.Zero
