import NewSpider.OneUnit
import NewSpider.OneCap

/-! # Soundness of the singleton multiplicity traversal

Each successful node either satisfies the probability budget directly,
passes a local upper-bound test, or splits into a family that contains
the actual remaining list. A distinguishing step fixes one nonmultiple
of five without imposing any restriction on the other labels.
-/
namespace NewSpider.OneSearch
open G45 S590.One

def Sound (test : Test) : Prop :=
  ∀ xs d m cap (Y : List ℕ), 2 ≤ d → Y.length = m →
    (∀ x ∈ Y, d ≤ x) → (fixed xs ++ Y).sum = 1169 →
    (∀ x ∈ fixed xs, 2 ≤ x) → test xs d m cap = true →
    2 * (scale : ℚ) * S590.One.Q (fixed xs ++ Y) ≤ (cap : ℚ)

theorem Q_perm {X Y : List ℕ} (hp : X.Perm Y) : S590.One.Q X = S590.One.Q Y := by
  let f := fun U _V : List ℕ =>
    (if U.sum = 577 ∨ U.sum = 578 then (1:ℚ) else 0) / (Y.length.choose U.length : ℚ)
  unfold S590.One.Q
  rw [hp.length_eq]
  refine splitEval_perm hp f ?_
  intro a b c d ha _
  simp only [f,ha.sum_eq,ha.length_eq]

theorem budget_perm {X Y : List ℕ} (hp : X.Perm Y) :
    S590.One.budget X = S590.One.budget Y := by
  simp only [S590.One.budget,hp.length_eq,hp.count_eq,(hp.map recip).sum_eq,
    (hp.map highMark).sum_eq,← show highMark = (fun d => if 4 ≤ d then recip d else 0) by rfl]

theorem insert_eq (d n : ℕ) (xs : Blocks) :
    fixed (insertBlock d n xs) = List.replicate n d ++ fixed xs := by
  cases n with
  | zero => rfl
  | succ n => rfl

theorem split_low (d : ℕ) (Y : List ℕ) (hy : ∀ a ∈ Y, d ≤ a) :
    ∃ t Z, Y.Perm (List.replicate t d ++ Z) ∧ ∀ a ∈ Z, d+1 ≤ a := by
  induction Y with
  | nil => exact ⟨0,[],.refl _,by simp⟩
  | cons a Y ih =>
    obtain ⟨t,Z,hp,hz⟩ := ih (fun v hv => hy _ (List.mem_cons_of_mem _ hv))
    by_cases he : a = d
    · subst a
      refine ⟨t+1,Z,?_,hz⟩
      rw [List.replicate_succ,List.cons_append]
      exact hp.cons _
    · refine ⟨t,a::Z,(hp.cons a).trans List.perm_middle.symm,?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · have := hy v List.mem_cons_self
        omega
      · exact hz _ hv

theorem nonmultiple (Y : List ℕ) (hy : Y.sum % 5 ≠ 0) :
    ∃ x Z, Y.Perm (x::Z) ∧ x % 5 ≠ 0 := by
  induction Y with
  | nil => simp at hy
  | cons a Y ih =>
    by_cases ha : a % 5 = 0
    · rw [List.sum_cons] at hy
      obtain ⟨x,Z,hp,hx⟩ := ih (by omega)
      exact ⟨x,a::Z,(hp.cons a).trans (List.Perm.swap _ _ _),hx⟩
    · exact ⟨a,Y,.refl _,ha⟩

theorem distinguish_sound {test : Test} (hs : Sound test)
    (xs : Blocks) (d m c : ℕ) (Y : List ℕ)
    (hd : 2 ≤ d) (hm : Y.length = m)
    (hy : ∀ x ∈ Y, d ≤ x) (hw : (fixed xs ++ Y).sum = 1169)
    (hx : ∀ x ∈ fixed xs, 2 ≤ x) (ht : distinguish test xs d m c = true) :
    2 * (scale : ℚ) * S590.One.Q (fixed xs ++ Y) ≤ (c : ℚ) := by
  simp only [distinguish,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true] at ht
  obtain ⟨⟨⟨⟨_,_⟩,h5⟩,_⟩,ht⟩ := ht
  have hsum : weight xs + Y.sum = 1169 := by rwa [weight_eq,← List.sum_append]
  obtain ⟨a,Z,hp,ha⟩ := nonmultiple Y (by omega)
  have hm' := hp.length_eq
  rw [List.length_cons] at hm'
  have ha' := hy a (hp.mem_iff.mpr List.mem_cons_self)
  have hZ : ∀ x ∈ Z, d ≤ x :=
    fun x h => hy x (hp.mem_iff.mpr (List.mem_cons_of_mem _ h))
  have hmin := min_weight d Z hZ
  rw [Nat.mul_comm,show Z.length = m-1 by omega] at hmin
  rw [hp.sum_eq,List.sum_cons] at hsum
  have hr : a ∈ List.range' d ((1169 - weight xs - (m-1)*d + 1) - d) :=
    List.mem_range'.mpr ⟨a-d,by omega,by rw [Nat.one_mul]; omega⟩
  have hskip : m = 1 → weight xs + a = 1169 := by
    intro h
    rw [List.length_eq_zero_iff.mp (show Z.length = 0 by omega),List.sum_nil] at hsum
    omega
  specialize ht a hr
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at ht
  have htested : test ((a,1)::xs) d (m-1) c = true := by
    rcases ht with (h | ⟨h,hn⟩) | h
    · exact (ha h).elim
    · exact (hn (hskip h)).elim
    · exact h
  have he : (fixed xs ++ Y).Perm (fixed ((a,1)::xs) ++ Z) :=
    (hp.append_left _).trans List.perm_middle
  have hx' : ∀ x ∈ fixed ((a,1)::xs), 2 ≤ x := by
    change ∀ x ∈ a::fixed xs, 2 ≤ x
    intro x h
    rcases List.mem_cons.mp h with rfl|h
    · omega
    · exact hx x h
  rw [Q_perm he]
  exact hs _ d _ _ Z hd (by omega) hZ (he.sum_eq.symm.trans hw) hx' htested

theorem visit_sound {test : Test} (hs : Sound test)
    (fuel : ℕ) (xs : Blocks) (d m : ℕ) (Y : List ℕ)
    (hd : 2 ≤ d) (hm : Y.length = m)
    (hy : ∀ x ∈ Y, d ≤ x) (hw : (fixed xs ++ Y).sum = 1169)
    (hx : ∀ x ∈ fixed xs, 2 ≤ x) (ht : visit test fuel xs d m = true) :
    S590.One.Q (fixed xs ++ Y) ≤ S590.One.budget (fixed xs ++ Y) := by
  induction fuel generalizing xs d m Y with
  | zero => simp [visit] at ht
  | succ fuel ih =>
    have finish : 2 * (scale:ℚ) * S590.One.Q (fixed xs ++ Y) ≤ (cap xs d m : ℚ) →
        S590.One.Q (fixed xs ++ Y) ≤ S590.One.budget (fixed xs ++ Y) := by
      intro h
      rw [← hm] at h
      have hscale : (0:ℚ) < scale := by unfold scale; positivity
      exact le_of_mul_le_mul_left (h.trans (cap_le xs d Y hd hx hy hw)) (by positivity)
    rw [visit] at ht
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ht
    rcases ht with ((hc | ht) | ht) | ⟨⟨_,_⟩,ht⟩
    · apply finish
      have hM : ∀ x ∈ fixed xs ++ Y, 2 ≤ x := fun x h =>
        (List.mem_append.mp h).elim (hx x) (fun h => hd.trans (hy x h))
      have hq : S590.One.Q (fixed xs ++ Y) ≤ 1 := mass_two _ hM 577
      refine (mul_le_mul_of_nonneg_left hq (by positivity : (0:ℚ) ≤ 2 * scale)).trans ?_
      rw [mul_one]
      exact_mod_cast hc
    · exact finish (hs xs d m _ Y hd hm hy hw hx ht)
    · exact finish (distinguish_sound hs xs d m _ Y hd hm hy hw hx ht)
    obtain ⟨k,Z,hp,hZ⟩ := split_low d Y hy
    have hk : m = k + Z.length := by simpa [hm] using hp.length_eq
    have hz : Z.length = m-k := by omega
    have he : (fixed xs ++ Y).Perm (fixed (insertBlock d k xs) ++ Z) := by
      rw [insert_eq,List.append_assoc]
      exact (hp.append_left _).trans (List.perm_append_comm_assoc _ _ _)
    have hx' : ∀ a ∈ fixed (insertBlock d k xs), 2 ≤ a := by
      intro a ha
      rw [insert_eq,List.mem_append] at ha
      rcases ha with ha | ha
      · exact (List.mem_replicate.mp ha).2.symm ▸ hd
      · exact hx _ ha
    have hsum : weight xs + d*k + Z.sum = 1169 := by
      have h := he.sum_eq.symm.trans hw
      rw [insert_eq,List.sum_append,List.sum_append,List.sum_replicate,smul_eq_mul,
          Nat.mul_comm k,← weight_eq] at h
      omega
    have hmin := min_weight _ _ hZ
    have heq : (d+1)*m = d*k + k + (d+1)*Z.length := by rw [hk]; ring
    let lo := (d+1)*m - (1169 - weight xs)
    have hlo : lo ≤ k := by unfold lo; omega
    have hr : k ∈ List.range' lo (m+1-lo) :=
      List.mem_range'.mpr ⟨k-lo,by omega,by rw [Nat.one_mul]; omega⟩
    have ht' := List.all_eq_true.mp ht k hr
    simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at ht'
    rcases ht' with ⟨h,hn⟩ | ht'
    · have hl : Z.length = 0 := by omega
      rw [List.length_eq_zero_iff.mp hl,List.sum_nil] at hsum
      omega
    rw [Q_perm he,budget_perm he]
    exact ih _ _ _ Z (by omega) hz hZ (he.sum_eq.symm.trans hw) hx' ht'

theorem byLength_sound {test : Test} (hs : Sound test)
    (M : List ℕ) (hM : ∀ x ∈ M, 2 ≤ x) (hw : M.sum = 1169)
    (ht : byLength test M.length = true) : S590.One.Q M ≤ S590.One.budget M :=
  visit_sound hs 592 [] 2 M.length M (by decide) rfl hM hw (by simp [fixed]) ht

theorem run_sound {test : Test} (hs : Sound test) (ht : run test = true)
    (M : List ℕ) (hM : ∀ x ∈ M, 2 ≤ x) (hw : M.sum = 1169) :
    S590.One.Q M ≤ S590.One.budget M := by
  have hu := min_weight _ _ hM
  have hl : M.length ≠ 0 := by intro h; simp [List.length_eq_zero_iff.mp h] at hw
  have hr : M.length ∈ List.range' 1 584 :=
    List.mem_range'.mpr ⟨M.length-1,by omega,by rw [Nat.one_mul]; omega⟩
  exact byLength_sound hs M hM hw (List.all_eq_true.mp ht M.length hr)

end NewSpider.OneSearch
