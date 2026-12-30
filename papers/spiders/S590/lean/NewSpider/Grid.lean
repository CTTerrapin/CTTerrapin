import NewSpider.GridAverage
import NewSpider.GridTable

/-! # Soundness of the parity grid fallback -/
namespace NewSpider.Grid
open DP Full G45

def level (σ : ℕ → ℕ) (X Y : List ℕ) (i j : ℕ) : ℕ :=
  units σ (X.take i) + units σ (Y.take j)

theorem ordered (σ : ℕ → ℕ) (X Y A D : List ℕ) (ha : A.Perm X) (hd : D.Perm Y) :
    Levels X.length Y.length (units σ (X++Y)) (level σ A D) := by
  constructor
  · intro i j k hj
    exact Nat.add_le_add_left (units_mono σ D hj) _
  · intro j i k hi
    exact Nat.add_le_add_right (units_mono σ A hi) _
  · simp [level,units,ex]
  · unfold level
    rw [← ha.length_eq,← hd.length_eq,List.take_length,List.take_length]
    unfold units ex
    rw [List.map_append,List.sum_append,(ha.map _).sum_eq,(hd.map _).sum_eq]

def atom (R : Reward) (σ : ℕ → ℕ) (m : ℕ) (U : List ℕ) : ℚ :=
  (get (R U.length) (ex σ U) : ℚ) / m.choose U.length

theorem atom_perm (R : Reward) (σ : ℕ → ℕ) (m : ℕ)
    (U V : List ℕ) (hp : U.Perm V) : atom R σ m U = atom R σ m V := by
  rw [atom,atom,hp.length_eq,ex,ex,(hp.map _).sum_eq]

theorem sum_bound (R : Reward) (σ : ℕ → ℕ) (X Y : List ℕ)
    (hx : ∀ x ∈ X, σ x % 2 = 1) (hy : ∀ x ∈ Y, σ x % 2 = 0) :
    ((cuts (X++Y)).map fun q => atom R σ (X.length+Y.length) q.1).sum ≤
    (total (table (input R X.length Y.length (units σ (X++Y)))) : ℚ) := by
  apply average _ _ _ _ (atom_perm R σ _)
  intro A D ha hd
  refine le_trans (le_of_eq ?_) (table_bound R (ordered σ X Y A D ha hd))
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  have hi' : i ≤ A.length := by rw [ha.length_eq]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hj' : j ≤ D.length := by rw [hd.length_eq]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [atom,ex_take σ A D (fun _ h => hx _ (ha.mem_iff.mp h)) (fun _ h => hy _ (hd.mem_iff.mp h))
    i j hi',List.length_append,List.length_take,List.length_take,min_eq_left hi',min_eq_left hj',
    term,rate,level,Nat.cast_mul,mul_div_assoc]

theorem sound (R : Full.Reward) (M : List ℕ) (σ : ℕ → ℕ) (cap : ℕ)
    (f : List ℕ → List ℕ → ℚ)
    (hf : ∀ U V, (U++V).Perm M → f U V ≤ (DP.get (R U.length) (DP.ex σ U) : ℚ))
    (ht : verify Nat.choose R M.length (DP.ex σ M) (Full.bits σ M) cap = true) :
    mass M f ≤ (cap : ℚ) := by
  obtain ⟨X,Y,hp,hx,hy⟩ := split σ M
  have hm : M.length = X.length+Y.length := hp.length_eq.trans List.length_append
  have hq : bits σ M = X.length := ((hp.map _).sum_eq).trans (bits_append σ X Y hx hy)
  have he : ex σ M = X.length + 2*units σ (X++Y) :=
    (hp.map σ).sum_eq.trans ((split_ex σ _).symm.trans (by rw [bits_append σ _ _ hx hy]))
  have htest : total (table (input R X.length Y.length (units σ (X++Y)))) ≤ cap := by
    rw [hm,hq,he] at ht
    apply of_decide_eq_true
    exact ht
  refine le_trans ?_ ((sum_bound R σ X Y hx hy).trans (show _ ≤ (cap:ℚ) by exact_mod_cast htest))
  let g := fun (U _V : List ℕ) => atom R σ (X.length+Y.length) U
  have hg : Sym g := fun _ _ _ _ h _ => atom_perm _ _ _ _ _ h
  change _ ≤ splitEval g (X++Y)
  rw [← splitEval_perm hp g hg,mass,splitEval]
  apply List.sum_le_sum
  intro q hq
  dsimp only [g,atom]
  rw [hm]
  exact div_le_div_of_nonneg_right (hf _ _ (cuts_perm hq)) (by positivity)

end NewSpider.Grid
