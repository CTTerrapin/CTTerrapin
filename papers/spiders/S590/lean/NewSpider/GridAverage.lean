import NewSpider.Full

/-! # Interleaving the odd and even excesses

The two internal orders are averaged independently. After fixing them,
each prefix of i odd and j even excesses has exactly the two binomial
multiplicities in the grid. Repeated label values are permitted.
-/
namespace NewSpider.Grid
open DP Full G45

private theorem exchange {α : Type} (l : List α) (n : ℕ) (f : ℕ → α → ℚ) :
    (∑ j ∈ Finset.range n, (l.map (f j)).sum) =
      (l.map (fun q => ∑ j ∈ Finset.range n, f j q)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [Finset.sum_add_distrib, ih]

theorem average (X Y : List ℕ) (g : List ℕ → ℚ) (C : ℚ)
    (hg : ∀ I I' : List ℕ, I.Perm I' → g I = g I')
    (h : ∀ A D : List ℕ, A.Perm X → D.Perm Y →
      (∑ i ∈ Finset.range (X.length+1), ∑ j ∈ Finset.range (Y.length+1),
        (X.length.choose i : ℚ) * (Y.length.choose j : ℚ) *
          g (A.take i ++ D.take j)) ≤ C) :
    ((cuts (X++Y)).map fun q => g q.1).sum ≤ C := by
  apply le_of_not_gt
  intro hbad
  have hu := fun (a b c d : List ℕ) ha (_ : List.Perm c d) => hg a b ha
  apply lt_irrefl (((cuts (X++Y)).map fun q => g q.1).sum)
  apply cuts_average X Y (fun I _ => g I) _ hu
  intro D hD
  let F := fun I : List ℕ => ∑ j ∈ Finset.range (Y.length+1),
    (Y.length.choose j:ℚ) * g (I ++ D.take j)
  have hf : ∀ a b c d : List ℕ, a.Perm b → c.Perm d → F a = F b := by
    intro a b c d ha _
    apply Finset.sum_congr rfl
    intro j _
    rw [hg _ _ (ha.append_right _)]
  have hinner : ((cuts ([]++X)).map (fun q => F q.1)).sum <
      ((cuts (X++Y)).map fun q => g q.1).sum := by
    apply cuts_average [] X (fun I _ => F I) _ hf
    intro A hA
    simp only [cuts,List.map_singleton,List.sum_singleton,List.nil_append,F,
      Finset.mul_sum,← mul_assoc]
    exact lt_of_le_of_lt (h A D hA hD) hbad
  simp only [← List.sum_map_mul_left]
  rw [exchange]
  exact hinner

theorem split (σ : ℕ → ℕ) (M : List ℕ) :
    ∃ X Y, M.Perm (X++Y) ∧ (∀ x ∈ X, σ x % 2 = 1) ∧ (∀ x ∈ Y, σ x % 2 = 0) := by
  induction M with
  | nil => exact ⟨[],[],.refl _,by simp,by simp⟩
  | cons a M ih =>
    obtain ⟨X,Y,hp,hx,hy⟩ := ih
    by_cases ha : σ a % 2 = 1
    · exact ⟨a::X,Y,hp.cons a,by simpa using And.intro ha hx,hy⟩
    · exact ⟨X,a::Y,(hp.cons a).trans List.perm_middle.symm,hx,
        by simpa using And.intro (show σ a % 2 = 0 by omega) hy⟩

theorem bits_append (σ : ℕ → ℕ) (X Y : List ℕ)
    (hx : ∀ x ∈ X, σ x % 2 = 1) (hy : ∀ x ∈ Y, σ x % 2 = 0) :
    bits σ (X++Y) = X.length := by
  have hf : X.map (fun x => σ x % 2) = X.map (fun _ => 1) :=
    List.map_congr_left hx
  have hg : Y.map (fun x => σ x % 2) = Y.map (fun _ => 0) :=
    List.map_congr_left hy
  simp [bits,ex,hf,hg,List.map_const']

theorem ex_take (σ : ℕ → ℕ) (X Y : List ℕ)
    (hx : ∀ x ∈ X, σ x % 2 = 1) (hy : ∀ x ∈ Y, σ x % 2 = 0)
    (i j : ℕ) (hi : i ≤ X.length) :
    ex σ (X.take i ++ Y.take j) =
      i + 2*(units σ (X.take i) + units σ (Y.take j)) := by
  rw [← split_ex,bits_append σ _ _ (fun _ h => hx _ (List.mem_of_mem_take h))
    (fun _ h => hy _ (List.mem_of_mem_take h)),List.length_take,min_eq_left hi]
  simp [units,ex]

theorem units_mono (σ : ℕ → ℕ) (M : List ℕ) :
    Monotone (fun i => units σ (M.take i)) := by
  intro i j hij
  obtain ⟨Y,hY⟩ := List.take_prefix_take_left (l:=M) hij
  simp only [units,ex,← hY,List.map_append,List.sum_append]
  omega

end NewSpider.Grid
