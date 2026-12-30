import NewSpiderExec.Full
import NewSpider.DP
import NewSpider.Parity

/-!
# Full-length parity deletion bound

Write each label's excess as a bit plus twice a number of units. A deletion
changes the bit count by either zero or one. Summing the corresponding
affine inequalities separately counts the two intercepts, while the common
slope depends only on the total units. Telescoping includes the empty and
the full prefix. Only the final bit count and units enter the limit.
-/
namespace NewSpider.Full
open G45 DP

abbrev bits (σ : ℕ → ℕ) (U : List ℕ) := ex (fun x => σ x % 2) U
abbrev units (σ : ℕ → ℕ) (U : List ℕ) := ex (fun x => σ x / 2) U

theorem split_ex (σ : ℕ → ℕ) (U : List ℕ) : bits σ U + 2*units σ U = ex σ U := by
  induction U with
  | nil => rfl
  | cons d U ih =>
    simp only [bits, units, ex, List.map_cons, List.sum_cons] at *
    omega

theorem bits_le (σ : ℕ → ℕ) (U : List ℕ) : bits σ U ≤ U.length := by
  induction U with
  | nil => exact le_rfl
  | cons d U ih =>
    simp only [bits, ex, List.length_cons, List.map_cons, List.sum_cons] at *
    omega

private def line (σ : ℕ → ℕ) (A B S Z : ℚ) (d : ℕ) : ℚ :=
  (if σ d % 2 = 0 then A else B) + S*(Z-((σ d / 2 : ℕ):ℚ))

private theorem line_sum (σ : ℕ → ℕ) (U : List ℕ) (A B S Z : ℚ) :
    (U.map (line σ A B S Z)).sum =
      ((U.length:ℚ)-bits σ U)*A + (bits σ U:ℚ)*B +
        S*((U.length:ℚ)*Z-units σ U) := by
  induction U with
  | nil => simp [ex, bits, units]
  | cons d U ih =>
    rw [List.map_cons, List.sum_cons, ih]
    simp only [line, bits, units, ex, List.map_cons, List.sum_cons,
      List.length_cons, Nat.cast_add, Nat.cast_one]
    rcases (show σ d % 2 = 0 ∨ σ d % 2 = 1 by omega) with hd|hd <;>
      simp only [hd, Nat.cast_zero, Nat.cast_one, Nat.one_ne_zero, if_true, if_false] <;> ring

def value (σ : ℕ → ℕ) (p : Layer) (U : List ℕ) : ℚ :=
  get (col p (bits σ U)) (units σ U)

theorem delete (σ : ℕ → ℕ) (U : List ℕ) (p : Layer) {n : ℕ}
    (hh : 0 < U.length) (ht : units σ U < n) :
    prior (value σ p) U ≤ (get
      (mix (U.length-bits σ U) (bits σ U) n (col p (bits σ U)) (col p (bits σ U-1)))
      (units σ U) : ℚ) := by
  have hle := bits_le σ U
  obtain ⟨A,B,S,ha,hb,hm⟩ := mix_bound
    (o := U.length-bits σ U) (e := bits σ U) (by omega)
    (col p (bits σ U)) (col p (bits σ U-1)) ht
  have hp : (0:ℚ) < U.length := by exact_mod_cast hh
  rw [prior, div_le_iff₀ hp, mul_comm _ (U.length:ℚ)]
  calc
    _ ≤ pick U (fun d _ => line σ A B S (units σ U) d) := by
      apply pick_le
      intro d X hd
      have he : σ d % 2 + bits σ X = bits σ U := (hd.map (fun x => σ x % 2)).sum_eq
      have hu : σ d / 2 + units σ X = units σ U := (hd.map (fun x => σ x / 2)).sum_eq
      have hle' : units σ X ≤ units σ U := by omega
      have eq : (units σ U:ℚ)-((σ d / 2:ℕ):ℚ) = (units σ X:ℚ) := by
        rw [← hu, Nat.cast_add, add_sub_cancel_left]
      rw [line, eq, value]
      split
      · rw [show bits σ X = bits σ U by omega]
        exact ha _ hle'
      · rw [show bits σ X = bits σ U - 1 by omega]
        exact hb _ hle'
    _ = _ := pick_eq U _ (line σ A B S (units σ U)) (by intros; rfl)
    _ ≤ _ := by
      rw [line_sum]
      rw [Nat.cast_sub hle, sub_add_cancel] at hm
      rw [← sub_one_mul]
      rw [← mul_assoc S]
      exact hm

theorem carry_size (p : Layer) (start h E e : ℕ) :
    (carry p start h E e).size = (E-e)/2+1 := by
  unfold carry
  split
  · exact Array.size_replicate
  · exact mix_size ..

theorem inject_value (r p : Row) (e t : ℕ) (ht : t < p.size) :
    get (inject r e p) t = get r (e+2*t) + get p t := by
  unfold inject
  split
  · rename_i hr
    have : r = #[] := by simpa using hr
    subst r
    simp [DP.get]
  · simp [DP.get, Array.getElem?_mapIdx, Array.getElem?_eq_getElem ht]

theorem layer_value (r : Row) (p : Layer) {start E h e t : ℕ} (eh : e ≤ h)
    (et : e+2*t ≤ E) :
    get (col (layer r p start E h) e) t =
      get r (e+2*t) + get (carry p start h E e) t := by
  have hm : e < min h E + 1 := by omega
  simp only [col, layer, Array.getElem?_ofFn, dif_pos hm, Option.getD_some]
  apply inject_value
  rw [carry_size]
  omega

theorem run_early (R : Reward) {start E h : ℕ} (he : h < start) :
    run R start E h = #[] := by
  cases h <;> rw [run,if_pos he]

theorem run_value (R : Reward) {start E h e t : ℕ} (hs : start ≤ h)
    (eh : e ≤ h) (et : e+2*t ≤ E) :
    get (col (run R start E h) e) t =
      get (R h) (e+2*t) + get (carry (run R start E (h-1)) start h E e) t := by
  cases h with
  | zero =>
    rw [run,if_neg (by omega),layer_value _ _ eh et]
    simp [carry,show start = 0 by omega]
  | succ h =>
    rw [run,if_neg (by omega),layer_value _ _ eh et]
    rfl

def potential (σ : ℕ → ℕ) (R : Reward) (start E : ℕ) : Potential :=
  fun U => value σ (run R start E U.length) U

theorem prior_zero (σ : ℕ → ℕ) (R : Reward) {start E : ℕ} (U : List ℕ)
    (hs : U.length ≤ start) : prior (potential σ R start E) U = 0 := by
  have hv : ∀ d X, (d::X).Perm U → potential σ R start E X = 0 := by
    intro d X hp
    have hx := hp.length_eq
    rw [List.length_cons] at hx
    rw [potential,run_early R (by omega)]
    simp [value,col,DP.get]
  rw [prior,pick_congr _ _ (fun _ _ => 0) hv,pick_const,mul_zero,zero_div]

theorem prior_bound (σ : ℕ → ℕ) (R : Reward) (start E : ℕ) (U : List ℕ)
    (ht : ex σ U ≤ E) :
    prior (potential σ R start E) U ≤
      (get (carry (run R start E (U.length-1)) start U.length E (bits σ U))
        (units σ U) : ℚ) := by
  by_cases hs : U.length ≤ start
  · rw [prior_zero σ R U hs]
    exact Nat.cast_nonneg _
  rw [carry,if_neg (by omega)]
  have hu := split_ex σ U
  refine le_trans (le_of_eq ?_) (delete σ U (run R start E (U.length-1)) (by omega) (by omega))
  apply congrArg (· / (U.length:ℚ))
  apply pick_congr
  intro d X hp
  have hx := hp.length_eq
  rw [List.length_cons] at hx
  rw [potential, show U.length-1 = X.length by omega]

theorem verify_last {R : Reward} {start m E e t : ℕ} {cap : Limit}
    (hs : verify R start m E cap = true) (eh : e ≤ m) (et : e+2*t=E) :
    get (col (run R start E m) e) t ≤ cap e t := by
  have hh := List.all_eq_true.mp hs e (List.mem_range.mpr (by omega))
  have he : (E-e)/2 = t := by omega
  simpa only [he, et, bne_self_eq_false, Bool.false_or, decide_eq_true_eq] using hh

theorem verify_sound {R : Reward} {start m E : ℕ} {cap : Limit}
    (σ : ℕ → ℕ) (M : List ℕ) (hm : M.length=m) (he : ex σ M = E)
    (f : List ℕ → List ℕ → ℚ)
    (early : ∀ U V, (U++V).Perm M → U.length < start → f U V=0)
    (row : ∀ U V, (U++V).Perm M → start ≤ U.length →
      f U V ≤ (get (R U.length) (ex σ U) : ℚ))
    (hs : verify R start m E cap = true) :
    mass M f ≤ (cap (ex (fun x => σ x%2) M) (ex (fun x => σ x/2) M):ℚ) := by
  have hstep : ∀ U V, (U,V) ∈ cuts M → U.length ≤ M.length →
      f U V + prior (potential σ R start E) U ≤ potential σ R start E U := by
    intro U V hc _
    have hp : (U++V).Perm M := cuts_perm hc
    have ht := ex_split hp σ
    have hue : ex σ U ≤ E := by omega
    by_cases hu : U.length < start
    · rw [early U V hp hu,prior_zero σ R U hu.le,add_zero,potential,value]
      exact Nat.cast_nonneg _
    · have hsplit := split_ex σ U
      refine (add_le_add (row U V hp (by omega)) (prior_bound σ R start E U hue)).trans ?_
      rw [potential,value,run_value R (by omega) (bits_le σ U) (by omega),
        Nat.cast_add,hsplit]
  have hb := telescope M M.length le_rfl f (potential σ R start E) hstep
  have htr : mass M f = mass M (fun U V => if U.length ≤ M.length then f U V else 0) := by
    apply mass_congr
    intro U V hc
    have h : (U++V).length = M.length := (cuts_perm hc).length_eq
    rw [List.length_append] at h
    rw [if_pos (by omega)]
  rw [htr]
  refine hb.trans ?_
  conv => rhs; rw [← mass_layer M M.length le_rfl (cap (bits σ M) (units σ M):ℚ)]
  apply mass_le
  intro U V hc
  split
  · rename_i hu
    have hp : (U++V).Perm M := cuts_perm hc
    have hv := hp.length_eq
    rw [List.length_append] at hv
    have hem : V = [] := List.length_eq_zero_iff.mp (by omega)
    subst V
    rw [List.append_nil] at hp
    have hbe : bits σ U = bits σ M := (hp.map (fun x => σ x%2)).sum_eq
    have hun : units σ U = units σ M := (hp.map (fun x => σ x/2)).sum_eq
    have pass := verify_last hs (show bits σ M ≤ m by rw [←hm]; exact bits_le σ M)
      ((split_ex σ M).trans he)
    rw [potential, value, hu, hm, hbe, hun]
    exact_mod_cast pass
  · exact le_rfl

end NewSpider.Full
