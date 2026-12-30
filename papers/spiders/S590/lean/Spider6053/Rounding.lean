import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum

/-!
Rational soundness of the arithmetic in Sections 4.3–4.5.
The scales S, Q are arbitrary positive natural numbers. All operations on
natural numbers model exact arithmetic, independently of machine word size.
-/
namespace Spider6053

/-- Ceiling division as implemented by the program. -/
def ceilDiv (x d : ℕ) : ℕ := (x + d - 1) / d

theorem roundDown (x d : ℕ) (hd : 0 < d) :
    ((x / d : ℕ) : ℚ) ≤ (x : ℚ) / d := by
  apply (le_div_iff₀ (by positivity : (0 : ℚ) < d)).2
  exact_mod_cast Nat.div_mul_le_self x d

theorem roundUp (x d : ℕ) (hd : 0 < d) :
    (x : ℚ) / d ≤ (ceilDiv x d : ℚ) := by
  apply (div_le_iff₀ (by positivity : (0 : ℚ) < d)).2
  have h := Nat.mod_lt (x + d - 1) hd
  have h' := Nat.div_add_mod (x + d - 1) d
  rw [Nat.mul_comm d] at h'
  have hn : x ≤ ceilDiv x d * d := by unfold ceilDiv; omega
  exact_mod_cast hn

theorem ceilDiv_le {x d k : ℕ} (hd : 0 < d) (h : x ≤ k * d) :
    ceilDiv x d ≤ k := by
  change (x + d - 1) / d ≤ k
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hd, Nat.succ_mul]
  omega

theorem common_multiplier {x y A D A' D' C C' : ℚ}
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 ≤ A) (hd : 0 ≤ D) (ha' : A ≤ A') (hd' : D ≤ D')
    (hc : C = x*A + y*D) (hc' : C' = x*A' + y*D')
    (hpos : 0 < C) : A * D * C' / C ≤ A' * D' := by
  apply (div_le_iff₀ hpos).2
  have h₁ := mul_nonneg (mul_nonneg (mul_nonneg hx ha) (ha.trans ha'))
    (sub_nonneg.mpr hd')
  have h₂ := mul_nonneg (mul_nonneg (mul_nonneg hy hd) (hd.trans hd'))
    (sub_nonneg.mpr ha')
  rw [hc, hc']
  linarith only [h₁, h₂]

def ratio0 (L z : ℕ) (C : ℚ) : ℚ :=
  1 + 2*z*((L : ℚ) - 2/C) / ((L : ℚ)*((L : ℚ)-1))

def R0 (L z : ℕ) (C : ℚ) : ℚ :=
  C + (2*(z : ℚ)/L) * (((L : ℚ)*C-2)/((L : ℚ)-1))

def R1 (L z : ℕ) (C : ℚ) : ℚ := 1+C+2*(z : ℚ)/L

theorem ratio0_eq {L z : ℕ} {C : ℚ} (hL : 2 ≤ L) (hc : 0 < C) :
    ratio0 L z C = R0 L z C / C := by
  have hL' : (1 : ℚ) < L := by exact_mod_cast (show 1 < L by omega)
  have hLm : 0 < (L : ℚ) - 1 := by linarith
  have hLp : 0 < (L : ℚ) := by linarith
  unfold ratio0 R0
  field_simp
  first | ring1 | left; ring1

theorem ratio0_mono {L z : ℕ} {C D : ℚ} (hL : 2 ≤ L)
    (hc : 0 < C) (h : C ≤ D) : ratio0 L z C ≤ ratio0 L z D := by
  have hL' : (1 : ℚ) < L := by exact_mod_cast (show 1 < L by omega)
  have hLm : 0 < (L : ℚ) - 1 := by linarith
  unfold ratio0
  exact add_le_add_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sub_le_sub_left
      (div_le_div_of_nonneg_left (by norm_num) hc h) _) (by positivity))
    (by positivity)) _

def floorMean (S w L : ℕ) : ℕ := S + w/L
def ceilMean (S w L : ℕ) : ℕ := S + ceilDiv w L
/-- Exact (unrounded) mean after selecting scaled reciprocal endpoints. -/
def meanAt (S w L : ℕ) : ℚ := 1 + (w : ℚ)/(S*L)

theorem scaledMean {S w L : ℕ} (hs : 0 < S) :
    (S : ℚ) * meanAt S w L = (S : ℚ) + (w : ℚ) / L := by
  unfold meanAt
  rw [mul_add, mul_one, ← div_div, ← mul_div_assoc, mul_div_cancel₀]
  positivity

theorem floorMean_le {S w L : ℕ} (hs : 0 < S) (hl : 0 < L) :
    (floorMean S w L : ℚ) ≤ (S : ℚ) * meanAt S w L := by
  rw [scaledMean hs, floorMean, Nat.cast_add]
  exact add_le_add_left (roundDown w L hl) _

theorem le_ceilMean {S w L : ℕ} (hs : 0 < S) (hl : 0 < L) :
    (S : ℚ) * meanAt S w L ≤ (ceilMean S w L : ℚ) := by
  rw [scaledMean hs, ceilMean, Nat.cast_add]
  exact add_le_add_left (roundUp w L hl) _


def ratioInt (S L z low : ℕ) : ℕ :=
  S + 2*z*(S*L - ceilDiv (2*S*S) low)/(L*(L-1))

def budget0 (S Q L z lo hi : ℕ) : ℕ :=
  Q * floorMean S hi L * ratioInt S L z (floorMean S lo L)

def budget1 (S Q L z lo : ℕ) : ℕ :=
  Q * S * (S + floorMean S lo L + 2*S*z/L)

/-- In particular unsigned subtraction in ratioInt cannot underflow. -/
theorem ceil_correction_le {S L low : ℕ} (hs : 0 < S) (hl : 2 ≤ L) (hb : S ≤ low) :
    ceilDiv (2*S*S) low ≤ S*L := by
  apply ceilDiv_le (lt_of_lt_of_le hs hb)
  have h : 2*S ≤ S*L := by rw [Nat.mul_comm 2]; exact Nat.mul_le_mul_left S hl
  exact Nat.mul_le_mul h hb

theorem ratioInt_le {S L z low : ℕ} {C : ℚ}
    (hs : 0 < S) (hl : 2 ≤ L) (hb : S ≤ low)
    (hlo : (low : ℚ) ≤ S*C) (hc : 0 < C) :
    (ratioInt S L z low : ℚ) ≤ S * ratio0 L z C := by
  have h₁ : 1 ≤ L := by omega
  have h₂ : 0 < L * (L - 1) := Nat.mul_pos (by omega) (by omega)
  have h₃ : (0 : ℚ) < L := by exact_mod_cast (show 0 < L by omega)
  have h₄ : (0 : ℚ) < (L : ℚ) - 1 := by
    have hh : (1 : ℚ) < L := by exact_mod_cast (show 1 < L by omega)
    linarith
  have hlow : 0 < low := lt_of_lt_of_le hs hb
  have hcceil : (S : ℚ)*(2/C) ≤ (ceilDiv (2*S*S) low : ℚ) := by
    apply le_trans _ (roundUp _ _ hlow)
    apply le_trans _ (div_le_div_of_nonneg_left (by positivity) (by positivity) hlo)
    push_cast
    apply le_of_eq
    field_simp
    ring
  rw [ratioInt, Nat.cast_add]
  apply le_trans (add_le_add_left (roundDown _ _ h₂) _)
  rw [Nat.cast_mul L, Nat.cast_sub h₁, Nat.cast_mul, Nat.cast_sub (ceil_correction_le hs hl hb)]
  push_cast
  calc
    _ ≤ (S : ℚ) + 2*z*(S*L-S*(2/C))/(L*((L : ℚ)-1)) :=
      add_le_add_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sub_le_sub_left hcceil _) (by positivity))
        (by positivity)) _
    _ = _ := by unfold ratio0; ring

theorem budget0_le {S Q L z lo hi : ℕ} {C : ℚ} (hs : 0 < S) (hl : 2 ≤ L)
    (hc : 0 < C) (hlo : meanAt S lo L ≤ C) :
    (budget0 S Q L z lo hi : ℚ) ≤
      (Q : ℚ) * S * S * (R0 L z C * meanAt S hi L / C) := by
  have hl' : 0 < L := by omega
  have h1 := (floorMean_le hs hl' (w := lo)).trans
    (mul_le_mul_of_nonneg_left hlo (by positivity))
  have h2 := ratioInt_le (z := z) hs hl (Nat.le_add_right S (lo/L)) h1 hc
  unfold budget0
  rw [Nat.cast_mul, Nat.cast_mul]
  apply le_trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (floorMean_le hs hl' (w := hi)) (Nat.cast_nonneg Q))
    h2 (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
      ((Nat.cast_nonneg _).trans (floorMean_le hs hl'))))
  rw [ratio0_eq hl hc]
  exact le_of_eq (by ring)

theorem budget1_le {S Q L z lo : ℕ} {C : ℚ} (hs : 0 < S) (hl : 0 < L)
    (hlo : meanAt S lo L ≤ C) :
    (budget1 S Q L z lo : ℚ) ≤ (Q : ℚ) * S * S * R1 L z C := by
  have h1 := (floorMean_le hs hl (w := lo)).trans
    (mul_le_mul_of_nonneg_left hlo (by positivity))
  unfold budget1
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_add]
  apply le_trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add_left h1 (S : ℚ)) (roundDown _ _ hl)) (by positivity))
  push_cast
  unfold R1
  exact le_of_eq (by ring)


theorem meanAt_pos (S w L : ℕ) : 0 < meanAt S w L := by
  unfold meanAt
  exact add_pos_of_pos_of_nonneg (by norm_num) (div_nonneg (by positivity) (by positivity))

/-- The multiplier is shared across all cuts when the two upper
    reciprocal sums are computed consistently. -/
theorem meanAt_split {S i j u v : ℕ} (hs : 0 < S) (hi : 0 < i) (hj : 0 < j) :
    meanAt S (u+v) (i+j) =
    (i : ℚ)/(i+j)*meanAt S u i + (j : ℚ)/(i+j)*meanAt S v j := by
  unfold meanAt
  push_cast
  field_simp
  ring

def roundedProb (Q n d : ℕ) := ceilDiv (n*Q) d

theorem le_roundedProb (Q n d : ℕ) (hd : 0 < d) :
    (Q : ℚ) * ((n : ℚ)/d) ≤ (roundedProb Q n d : ℚ) := by
  apply le_trans _ (roundUp _ _ hd)
  rw [Nat.cast_mul]
  exact le_of_eq (by ring)

theorem roundedProb_le (Q n d : ℕ) (hd : 0 < d) (h : n ≤ d) :
    roundedProb Q n d ≤ Q := by
  apply ceilDiv_le hd
  rw [Nat.mul_comm Q]
  exact Nat.mul_le_mul_right Q h

def cost0 (S Q n d i j u v : ℕ) : ℕ :=
  roundedProb Q n d * ceilMean S u i * ceilMean S v j

/-- Upper score for a group with weight B-1 or B. Here i and j are
    the two side lengths, n/d the exact multiplicity ratio. -/
theorem cost0_ge {S Q n d i j u v : ℕ} {A D C : ℚ}
    (hs : 0 < S) (hi : 0 < i) (hj : 0 < j) (hden : 0 < d)
    (ha : 0 ≤ A) (hd : 0 ≤ D) (hc : 0 < C)
    (heq : C = (i : ℚ)/(i+j)*A + (j : ℚ)/(i+j)*D)
    (hua : A ≤ meanAt S u i) (hud : D ≤ meanAt S v j) :
    (Q : ℚ) * S * S * (((n : ℚ)/d * A * D) * meanAt S (u+v) (i+j) / C)
      ≤ (cost0 S Q n d i j u v : ℚ) := by
  have hc' := meanAt_split (u := u) (v := v) hs hi hj
  have h := common_multiplier (x := (i : ℚ)/(i+j)) (y := (j : ℚ)/(i+j))
    (div_nonneg (by positivity) (by positivity))
    (div_nonneg (by positivity) (by positivity)) ha hd hua hud heq hc' hc
  have hn : 0 ≤ (n : ℚ)/d := div_nonneg (by positivity) (by positivity)
  calc
    _ = ((Q : ℚ)*((n : ℚ)/d))*S*S*(A*D*meanAt S (u+v) (i+j)/C) := by ring
    _ ≤ ((Q : ℚ)*((n : ℚ)/d))*S*S*(meanAt S u i*meanAt S v j) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = ((Q : ℚ)*((n : ℚ)/d))*(S*meanAt S u i)*(S*meanAt S v j) := by ring
    _ ≤ _ := by
      unfold cost0
      rw [Nat.cast_mul, Nat.cast_mul]
      have hu := meanAt_pos S u i
      have hv := meanAt_pos S v j
      exact mul_le_mul (mul_le_mul (le_roundedProb Q n d hden) (le_ceilMean hs hi)
        (by positivity) (by positivity)) (le_ceilMean hs hj) (by positivity) (by positivity)

def cost1 (S Q n d i j u v : ℕ) (a b : Bool) : ℕ :=
  roundedProb Q n d * S * ((if a then ceilMean S u i else 0) +
    (if b then ceilMean S v j else 0))

private theorem selectedMean {S i u : ℕ} {A : ℚ} (a : Bool)
    (hs : 0 < S) (hi : 0 < i) (hua : A ≤ meanAt S u i) :
    (S : ℚ) * (if a then A else 0) ≤ ((if a then ceilMean S u i else 0 : ℕ) : ℚ) := by
  cases a
  · simp
  · exact (mul_le_mul_of_nonneg_left hua (Nat.cast_nonneg S)).trans (le_ceilMean hs hi)

/-- The indicators a,b select A or D according to the one-singleton row. -/
theorem cost1_ge {S Q n d i j u v : ℕ} {A D : ℚ} (a b : Bool)
    (hs : 0 < S) (hi : 0 < i) (hj : 0 < j) (hden : 0 < d)
    (ha : 0 ≤ A) (hd : 0 ≤ D)
    (hua : A ≤ meanAt S u i) (hud : D ≤ meanAt S v j) :
    (Q : ℚ) * S * S * ((n : ℚ)/d * ((if a then A else 0) + (if b then D else 0)))
      ≤ (cost1 S Q n d i j u v a b : ℚ) := by
  have hA : 0 ≤ (if a then A else 0) := by split <;> simp [ha]
  have hD : 0 ≤ (if b then D else 0) := by split <;> simp [hd]
  unfold cost1
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add]
  apply le_trans _ (mul_le_mul
    (mul_le_mul_of_nonneg_right (le_roundedProb Q n d hden) (Nat.cast_nonneg S))
    (add_le_add (selectedMean a hs hi hua) (selectedMean b hs hj hud))
    (by positivity) (by positivity))
  exact le_of_eq (by ring)


/-- If every group satisfies the bound from cost0_ge (with a common
    multiplier), the strict integer test proves positivity for that sum. -/
theorem sound0 {ι : Type*} {S Q L z lo hi : ℕ} {C : ℚ} (t : Finset ι)
    (exactCost : ι → ℚ) (score : ι → ℕ)
    (hs : 0 < S) (hl : 2 ≤ L) (hc : 0 < C) (hlo : meanAt S lo L ≤ C)
    (hcost : ∀ k ∈ t, (Q : ℚ)*S*S*(exactCost k * meanAt S hi L / C) ≤ score k)
    (hpass : (∑ k ∈ t, score k) < budget0 S Q L z lo hi) :
    (∑ k ∈ t, exactCost k) < R0 L z C := by
  have htest : (∑ k ∈ t, (score k : ℚ)) < (budget0 S Q L z lo hi : ℚ) := by
    exact_mod_cast hpass
  have h := lt_of_le_of_lt (Finset.sum_le_sum hcost)
    (htest.trans_le (budget0_le hs hl hc hlo))
  simp only [div_eq_mul_inv, ← Finset.mul_sum, ← Finset.sum_mul] at h
  have h' := lt_of_mul_lt_mul_left h (by positivity)
  have h'' := lt_of_mul_lt_mul_right h' (inv_nonneg.mpr hc.le)
  exact lt_of_mul_lt_mul_right h'' (meanAt_pos _ _ _).le

/-- Strict integer test for one singleton, with group bounds as in cost1_ge. -/
theorem sound1 {ι : Type*} {S Q L z lo : ℕ} {C : ℚ} (t : Finset ι)
    (exactCost : ι → ℚ) (score : ι → ℕ)
    (hs : 0 < S) (hl : 0 < L) (hlo : meanAt S lo L ≤ C)
    (hcost : ∀ k ∈ t, (Q : ℚ)*S*S*exactCost k ≤ score k)
    (hpass : (∑ k ∈ t, score k) < budget1 S Q L z lo) :
    (∑ k ∈ t, exactCost k) < R1 L z C := by
  have htest : (∑ k ∈ t, (score k : ℚ)) < (budget1 S Q L z lo : ℚ) := by
    exact_mod_cast hpass
  have h := lt_of_le_of_lt (Finset.sum_le_sum hcost)
    (htest.trans_le (budget1_le hs hl hlo))
  rw [← Finset.mul_sum] at h
  exact lt_of_mul_lt_mul_left h (by positivity)

/-- Numerical margins in Section 4.5. These are arithmetic checks only,
    independent of the combinatorial proof of the input bounds. -/
theorem size_margins :
    let S := 2^27
    let Q := 2^48
    431149389 < (2:ℕ)^29 ∧
    54*(54*Q + 2^30)*4*S^2 < 2^116 ∧
    2*S^2 + 2*S < 2^56 ∧
    2*2756^2*S < 2^52 ∧
    2^54*Q + 2^54 < 2^103 := by decide


/-! The dynamic program for a node. The allowed-state predicate encodes the
    two row endpoints and the cutoff B. A zero value for a disallowed state
    also implements the empty-predecessor convention in Section 4.4. -/
def dpRow (gap : ℕ) (allowed : ℕ → ℕ → Bool) (g : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, t => if allowed 0 t then g 0 t else 0
  | h+1, t => if allowed (h+1) t then
      g (h+1) t + (Finset.range (t+1-gap)).sup (dpRow gap allowed g h)
    else 0

/-- Every actual increasing prefix path is bounded. Once its weight exceeds
    B we retain the bound at the previous stage, even if no later row exists. -/
theorem dp_sound {gap B m cap : ℕ} (allowed : ℕ → ℕ → Bool)
    (g : ℕ → ℕ → ℕ) (t : ℕ → ℕ)
    (hstart : t 0 = 0)
    (hgap : ∀ h < m, t h + gap ≤ t (h+1))
    (hok : ∀ h ≤ m, t h ≤ B → allowed h (t h) = true)
    (hstop : ∀ h ≤ m, B < t h → g h (t h) = 0)
    (htest : ∀ h ≤ m, ∀ w, allowed h w = true → dpRow gap allowed g h w < cap) :
    (∑ h ∈ Finset.range (m+1), g h (t h)) < cap := by
  have aux : ∀ n ≤ m,
      (∑ h ∈ Finset.range (n+1), g h (t h)) < cap ∧
      (t n ≤ B → (∑ h ∈ Finset.range (n+1), g h (t h)) ≤ dpRow gap allowed g n (t n)) := by
    intro n
    induction n with
    | zero =>
      intro _
      have ha := hok 0 (Nat.zero_le m) (by omega)
      have ht := htest 0 (Nat.zero_le m) (t 0) ha
      simp only [dpRow, ha, if_true] at ht
      simp [dpRow, ha, ht]
    | succ n ih =>
      intro hn
      obtain ⟨hprev, hprev'⟩ := ih (by omega)
      have hstep := hgap n hn
      rw [Finset.sum_range_succ]
      by_cases hsmall : t (n+1) ≤ B
      · have ha := hok _ hn hsmall
        have hpred : t n ∈ Finset.range (t (n+1)+1-gap) :=
          Finset.mem_range.mpr (by omega)
        have hh := (hprev' (by omega)).trans
          (Finset.le_sup (f := dpRow gap allowed g n) hpred)
        have hcur : (∑ h ∈ Finset.range (n+1), g h (t h)) + g (n+1) (t (n+1)) ≤
            dpRow gap allowed g (n+1) (t (n+1)) := by
          rw [dpRow, if_pos ha, Nat.add_comm]
          exact Nat.add_le_add_left hh _
        exact ⟨lt_of_le_of_lt hcur (htest _ hn _ ha), fun _ => hcur⟩
      · simp [hstop _ hn (Nat.lt_of_not_ge hsmall), hprev, hsmall]
  exact (aux m le_rfl).1

theorem average_lt {α : Type*} {R : ℚ} {Ω : Finset α} (f : α → ℚ)
    (hne : Ω.Nonempty) (h : ∀ x ∈ Ω, f x < R) :
    (∑ x ∈ Ω, f x) / Ω.card < R := by
  have hp := Finset.card_pos.mpr hne
  apply (div_lt_iff₀ (by positivity : (0 : ℚ) < Ω.card)).2
  have hsum := Finset.sum_lt_sum_of_nonempty hne h
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm] at hsum
  exact hsum


section Permutation
variable {α : Type*} [Fintype α]

private theorem perm_of_same_size (U V : Finset α) (heq : U.card = V.card) :
    ∃ σ : Equiv.Perm α, U.map σ.toEmbedding = V := by
  classical
  have h : Fintype.card {x // x ∈ U} = Fintype.card {x // x ∈ V} := by
    rw [Fintype.card_coe, Fintype.card_coe, heq]
  let e := Fintype.equivOfCardEq h
  let f := Fintype.equivOfCardEq (Fintype.card_compl_eq_card_compl _ _ h)
  refine ⟨Equiv.subtypeCongr e f, Finset.eq_of_subset_of_card_le ?_ (by simp [heq])⟩
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
  change Equiv.subtypeCongr e f x ∈ V
  simp only [Equiv.subtypeCongr, Equiv.trans_apply, Equiv.sumCongr_apply]
  rw [Equiv.sumCompl_apply_symm_of_pos _ _ hx, Sum.map_inl, Equiv.sumCompl_apply_inl]
  exact (e ⟨x,hx⟩).property

private theorem relabel_subsets (h : ℕ) (f : Finset α → ℚ) (σ : Equiv.Perm α) :
    (∑ U ∈ Finset.univ.powersetCard h, f (U.map σ.toEmbedding)) =
    ∑ U ∈ Finset.univ.powersetCard h, f U := by
  apply Finset.sum_bij (fun U _ => U.map σ.toEmbedding)
  · intro U hU
    simpa using hU
  · exact fun _ _ _ _ h' => Finset.map_injective _ h'
  · intro U hU
    refine ⟨U.map σ.symm.toEmbedding, by simpa using hU, ?_⟩
    ext x
    simp
  · intros; rfl

variable [Fintype (Equiv.Perm α)]

private theorem relabel_total (U V : Finset α) (heq : U.card = V.card) (f : Finset α → ℚ) :
    (∑ σ : Equiv.Perm α, f (V.map σ.toEmbedding)) =
    ∑ σ : Equiv.Perm α, f (U.map σ.toEmbedding) := by
  obtain ⟨τ,rfl⟩ := perm_of_same_size U V heq
  simp only [Finset.map_map]
  exact (τ.symm.equivCongr (Equiv.refl α)).sum_comp
    (fun σ : Equiv.Perm α => f (U.map σ.toEmbedding))

/-- For a fixed set U of h positions (e.g. a prefix), average the corresponding
    subset contribution over all permutations of the unknown labels, with
    factor choose(m,h). This gives the exact sum over all h-subsets. -/
theorem prefix_average (U : Finset α) (f : Finset α → ℚ) :
    (∑ σ : Equiv.Perm α, ((Fintype.card α).choose U.card : ℚ) *
      f (U.map σ.toEmbedding)) / (Fintype.card (Equiv.Perm α) : ℚ) =
    ∑ V ∈ Finset.univ.powersetCard U.card, f V := by
  have hp : 0 < Fintype.card (Equiv.Perm α) := Fintype.card_pos
  apply (div_eq_iff (by positivity : (Fintype.card (Equiv.Perm α) : ℚ) ≠ 0)).2
  let T := Finset.univ.powersetCard (α := α) U.card
  calc
    _ = ∑ _V ∈ T, ∑ σ : Equiv.Perm α, f (U.map σ.toEmbedding) := by
      rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      simp only [T, Finset.card_powersetCard, Finset.card_univ]
    _ = ∑ V ∈ T, ∑ σ : Equiv.Perm α, f (V.map σ.toEmbedding) := by
      apply Finset.sum_congr rfl
      intro V hV
      exact (relabel_total U V (Finset.mem_powersetCard.mp hV).2.symm f).symm
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [T, relabel_subsets, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      ring


/-- The same permutation can serve every group in a node, even at different
    lengths. No independence of the chosen subsets is required. -/
theorem shared_average_lt {ι : Type*} {R : ℚ} (t : Finset ι)
    (U : ι → Finset α) (f : ι → Finset α → ℚ)
    (h : ∀ σ : Equiv.Perm α, (∑ i ∈ t, ((Fintype.card α).choose (U i).card : ℚ) *
        f i ((U i).map σ.toEmbedding)) < R) :
    (∑ i ∈ t, ∑ V ∈ Finset.univ.powersetCard (U i).card, f i V) < R := by
  have hmean := average_lt (Ω := Finset.univ)
    (fun σ : Equiv.Perm α => ∑ i ∈ t, ((Fintype.card α).choose (U i).card : ℚ) *
      f i ((U i).map σ.toEmbedding)) Finset.univ_nonempty (fun σ _ => h σ)
  rw [Finset.card_univ, Finset.sum_comm, div_eq_mul_inv, Finset.sum_mul] at hmean
  simp only [← div_eq_mul_inv, prefix_average] at hmean
  exact hmean

end Permutation


/-! Reciprocal endpoint bounds, including the symbol representing all values
    above B. The functions u and v are the upper and lower scaled
    reciprocals of a label, respectively. -/

def recip (d : ℕ) : ℚ := 1 / ((d-1 : ℕ) : ℚ)

theorem fixed_endpoints (S d : ℕ) (hd : 2 ≤ d) :
    ((S/(d-1) : ℕ) : ℚ) ≤ S*recip d ∧
    (S : ℚ)*recip d ≤ ceilDiv S (d-1) := by
  have h : 0 < d-1 := by omega
  unfold recip
  rw [← mul_div_assoc, mul_one]
  exact ⟨roundDown S _ h, roundUp S _ h⟩

theorem unknown_endpoints (S d k : ℕ) (hk : 0 < k) (hd : k+1 ≤ d) :
    0 ≤ (S : ℚ)*recip d ∧ (S : ℚ)*recip d ≤ ceilDiv S k := by
  have h : (k : ℚ) ≤ ((d-1 : ℕ) : ℚ) := by exact_mod_cast (show k ≤ d-1 by omega)
  unfold recip
  rw [← mul_div_assoc, mul_one]
  exact ⟨div_nonneg (by positivity) (by positivity),
    (div_le_div_of_nonneg_left (by positivity) (by positivity) h).trans (roundUp S _ hk)⟩

section LabelMeans
variable {α : Type*}

/-- f is the exact reciprocal of the part carried by each label. -/
def labelMean (t : Finset α) (f : α → ℚ) : ℚ :=
  1 + (∑ a ∈ t, f a) / t.card

theorem labelMean_bounds {S : ℕ} (hs : 0 < S) (t : Finset α)
    (f : α → ℚ) (u v : α → ℕ)
    (h : ∀ a ∈ t, (v a : ℚ) ≤ S*f a ∧ (S : ℚ)*f a ≤ u a) :
    meanAt S (∑ a ∈ t, v a) t.card ≤ labelMean t f ∧
    labelMean t f ≤ meanAt S (∑ a ∈ t, u a) t.card := by
  have h₁ := Finset.sum_le_sum (s := t) (fun a ha => (h a ha).1)
  have h₂ := Finset.sum_le_sum (s := t) (fun a ha => (h a ha).2)
  rw [← Finset.mul_sum] at h₁ h₂
  constructor <;>
    apply (mul_le_mul_iff_of_pos_left (show (0 : ℚ) < S by positivity)).mp <;>
    rw [scaledMean hs, labelMean, mul_add, mul_one, ← mul_div_assoc, Nat.cast_sum]
  · exact add_le_add_left (div_le_div_of_nonneg_right h₁ (by positivity)) _
  · exact add_le_add_left (div_le_div_of_nonneg_right h₂ (by positivity)) _

theorem labelMean_split [DecidableEq α] {U V : Finset α} (f : α → ℚ)
    (hu : U.Nonempty) (hv : V.Nonempty) (hd : Disjoint U V) :
    labelMean (U ∪ V) f =
      (U.card : ℚ)/(U.card+V.card) * labelMean U f +
      (V.card : ℚ)/(U.card+V.card) * labelMean V f := by
  have h₁ := Finset.card_pos.mpr hu
  have h₂ := Finset.card_pos.mpr hv
  unfold labelMean
  rw [Finset.sum_union hd, Finset.card_union_of_disjoint hd, Nat.cast_add]
  field_simp
  ring
end LabelMeans


/-- The interval used for row h, where gap = k+1, x is the fixed weight,
    and lo and hi bound the final nonunit total. -/
def rowAllowed (gap B m x lo hi h t : ℕ) : Bool :=
  decide (h ≤ m ∧ t ≤ B ∧ h*gap ≤ t ∧ x+t+(m-h)*gap ≤ hi ∧
      (h = 0 → t = 0) ∧ (h = m → lo ≤ x+t))

private theorem prefix_growth {gap m : ℕ} (t : ℕ → ℕ)
    (hgap : ∀ h < m, t h + gap ≤ t (h+1)) {i j : ℕ} (hij : i ≤ j) (hjm : j ≤ m) :
    t i + (j-i)*gap ≤ t j := by
  induction j with
  | zero => simp [Nat.eq_zero_of_le_zero hij]
  | succ j ih =>
    by_cases heq : i = j+1
    · simp [heq]
    have hle : i ≤ j := by omega
    rw [show j+1-i = (j-i)+1 by omega, Nat.succ_mul, ← Nat.add_assoc]
    exact (Nat.add_le_add_right (ih hle (by omega)) _).trans (hgap j hjm)

/-- Thus no actual prefix of weight at most B is discarded by the intervals. -/
theorem row_allowed {gap B m x lo hi : ℕ} (t : ℕ → ℕ)
    (hstart : t 0 = 0) (hgap : ∀ h < m, t h + gap ≤ t (h+1))
    (hlo : lo ≤ x + t m) (hhi : x + t m ≤ hi)
    (h : ℕ) (hh : h ≤ m) (hb : t h ≤ B) :
    rowAllowed gap B m x lo hi h (t h) = true := by
  have h₁ := prefix_growth t hgap (Nat.zero_le h) hh
  have h₂ := prefix_growth t hgap hh le_rfl
  simp only [Nat.sub_zero, hstart, zero_add] at h₁
  unfold rowAllowed
  apply decide_eq_true
  exact ⟨hh,hb,h₁,by omega,by rintro rfl; exact hstart,by rintro rfl; exact hlo⟩


/-!
Combining the bounds. A node supplies a weight path for each permutation
and a grouping of its subtractions. Its score accounting must be established
by the enumerator. It is intentionally a hypothesis, separate from the
soundness of the arithmetic and the maximum over possible paths.
-/
section Node
variable {α ι : Type*} [Fintype α]

structure BoundNode (α ι : Type*) [Fintype α] where
  gap : ℕ
  B : ℕ
  x : ℕ
  lower : ℕ
  upper : ℕ
  path : Equiv.Perm α → ℕ → ℕ
  groups : Finset ι
  positions : ι → Finset α
  contribution : ι → Finset α → ℚ
  score : Equiv.Perm α → ι → ℕ
  row : ℕ → ℕ → ℕ
  start : ∀ σ, path σ 0 = 0
  step : ∀ σ h, h < Fintype.card α → path σ h + gap ≤ path σ (h+1)
  lo : ∀ σ, lower ≤ x + path σ (Fintype.card α)
  hi : ∀ σ, x + path σ (Fintype.card α) ≤ upper
  cutoff : ∀ σ h, h ≤ Fintype.card α → B < path σ h → row h (path σ h) = 0
  accounting : ∀ σ, (∑ i ∈ groups, score σ i) ≤
    ∑ h ∈ Finset.range (Fintype.card α + 1), row h (path σ h)

namespace BoundNode
variable (N : BoundNode α ι)

def allowed := rowAllowed N.gap N.B (Fintype.card α) N.x N.lower N.upper

def passes (cap : ℕ) : Prop :=
  ∀ h ≤ Fintype.card α, ∀ w, N.allowed h w = true →
    dpRow N.gap N.allowed N.row h w < cap

def weighted (σ : Equiv.Perm α) (i : ι) : ℚ :=
  ((Fintype.card α).choose (N.positions i).card : ℚ) *
    N.contribution i ((N.positions i).map σ.toEmbedding)

def subtraction : ℚ :=
  ∑ i ∈ N.groups, ∑ V ∈ Finset.univ.powersetCard (N.positions i).card, N.contribution i V

theorem score_lt {cap : ℕ} (hpass : N.passes cap) (σ : Equiv.Perm α) :
    (∑ i ∈ N.groups, N.score σ i) < cap := by
  apply lt_of_le_of_lt (N.accounting σ)
  exact dp_sound N.allowed N.row (N.path σ) (N.start σ) (N.step σ)
    (row_allowed _ (N.start σ) (N.step σ) (N.lo σ) (N.hi σ)) (N.cutoff σ) hpass

variable [Fintype (Equiv.Perm α)]

theorem certify0 {S Q L z lo hi : ℕ} {C : ℚ}
    (hs : 0 < S) (hl : 2 ≤ L) (hc : 0 < C) (hlo : meanAt S lo L ≤ C)
    (hcost : ∀ σ i, i ∈ N.groups →
      (Q : ℚ)*S*S*(N.weighted σ i * meanAt S hi L / C) ≤ N.score σ i)
    (hpass : N.passes (budget0 S Q L z lo hi)) :
    N.subtraction < R0 L z C := by
  apply shared_average_lt N.groups N.positions N.contribution
  intro σ
  exact sound0 N.groups (N.weighted σ) (N.score σ) hs hl hc hlo
    (hcost σ) (N.score_lt hpass σ)

theorem certify1 {S Q L z lo : ℕ} {C : ℚ}
    (hs : 0 < S) (hl : 0 < L) (hlo : meanAt S lo L ≤ C)
    (hcost : ∀ σ i, i ∈ N.groups → (Q : ℚ)*S*S*N.weighted σ i ≤ N.score σ i)
    (hpass : N.passes (budget1 S Q L z lo)) :
    N.subtraction < R1 L z C := by
  apply shared_average_lt N.groups N.positions N.contribution
  intro σ
  exact sound1 N.groups (N.weighted σ) (N.score σ) hs hl hlo
    (hcost σ) (N.score_lt hpass σ)

end BoundNode
end Node


/-! Overflow estimates for individual groups and accumulated rows. -/

theorem ceilMean_le {S w i : ℕ} (hi : 0 < i) (hw : w ≤ S*i) :
    ceilMean S w i ≤ 2*S := by
  have := ceilDiv_le hi hw
  unfold ceilMean
  omega

theorem cost0_le {S Q n d i j u v : ℕ}
    (hi : 0 < i) (hj : 0 < j) (hu : u ≤ S*i) (hv : v ≤ S*j) :
    cost0 S Q n d i j u v ≤ roundedProb Q n d * (4*S^2) := by
  unfold cost0
  rw [Nat.mul_assoc, show 4*S^2 = (2*S)*(2*S) by ring]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (ceilMean_le hi hu) (ceilMean_le hj hv))

theorem cost1_le {S Q n d i j u v : ℕ} (a b : Bool)
    (hi : 0 < i) (hj : 0 < j) (hu : u ≤ S*i) (hv : v ≤ S*j) :
    cost1 S Q n d i j u v a b ≤ roundedProb Q n d * (4*S^2) := by
  unfold cost1
  rw [Nat.mul_assoc, show 4*S^2 = S*(2*S+2*S) by ring]
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_left
  have ha := ceilMean_le hi hu
  have hb := ceilMean_le hj hv
  split <;> split <;> omega

theorem ceilDiv_error (x d : ℕ) (hd : 0 < d) :
    (ceilDiv x d : ℚ) ≤ (x : ℚ)/d + 1 := by
  apply le_trans (roundDown _ _ hd)
  apply (div_le_iff₀ (by positivity : (0 : ℚ) < d)).2
  rw [add_mul, div_mul_cancel₀ _ (by positivity : (d : ℚ) ≠ 0), one_mul]
  exact_mod_cast Nat.sub_le (x+d) 1

/-- At a fixed h,t the exact mass sums to at most 54, and each rounding
    costs at most one additional unit of probability. -/
theorem row_score_bound {ι : Type*} {Q S : ℕ} (t : Finset ι) (n d score : ι → ℕ)
    (hd : ∀ i ∈ t, 0 < d i)
    (hmass : (∑ i ∈ t, (n i : ℚ)/d i) ≤ 54)
    (hcard : t.card ≤ 2^30)
    (hcost : ∀ i ∈ t, score i ≤ roundedProb Q (n i) (d i) * (4*S^2)) :
    (∑ i ∈ t, score i) ≤ (54*Q+2^30)*(4*S^2) := by
  apply le_trans (Finset.sum_le_sum hcost)
  rw [← Finset.sum_mul]
  apply Nat.mul_le_mul_right
  have ht : (∑ i ∈ t, (roundedProb Q (n i) (d i) : ℚ)) ≤ 54*(Q : ℚ)+2^30 := by
    calc
      _ ≤ ∑ i ∈ t, ((Q : ℚ)*((n i : ℚ)/d i) + 1) := by
        apply Finset.sum_le_sum
        intro i hi
        apply le_trans (ceilDiv_error _ _ (hd i hi))
        rw [Nat.cast_mul]
        exact le_of_eq (by ring)
      _ = (Q : ℚ)*(∑ i ∈ t, (n i : ℚ)/d i) + t.card := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ _ := by
        rw [mul_comm 54]
        exact add_le_add (mul_le_mul_of_nonneg_left hmass (by positivity)) (by exact_mod_cast hcard)
  exact_mod_cast ht

end Spider6053
