import IU931PairMeagre

/-! Decreasing ambient opens for the relative pair spaces in Miller's
construction. Their intersections with each specified space are dense. -/

namespace InvariantsUniversality.ProductsAndOrbit931
open Set CubeTrace
open JPCube (Cantor)

private theorem ambient_opens {Y : Type*} [TopologicalSpace Y] (S : Set Y)
    [BaireSpace S] (R : Set Y) (me : IsMeagre ((Subtype.val : S → Y) ⁻¹' R)) :
    ∃ U : ℕ → Set Y, (∀ n, IsOpen (U n)) ∧
      (∀ n, Dense ((Subtype.val : S → Y) ⁻¹' U n)) ∧ Antitone U ∧
      ∀ p ∈ S, (∀ n, p ∈ U n) → p ∉ R := by
  obtain ⟨T, ho, hd, hc, sub⟩ := mem_residual_iff.mp me
  have dense : Dense (⋂₀ T) :=
    dense_of_mem_residual (mem_residual_iff.mpr ⟨T, ho, hd, hc, Subset.rfl⟩)
  obtain ⟨V, ov, eq⟩ := (IsGδ.sInter (fun t ht => (ho t ht).isGδ) hc).eq_iInter_nat
  choose W ow lift using fun n => isOpen_induced_iff.mp (ov n)
  refine ⟨fun n => ⋂ k ∈ Iic n, W k,
    fun n => (finite_Iic n).isOpen_biInter fun k _ => ow k, ?_, ?_, ?_⟩
  · intro n
    apply dense.mono
    intro p hp
    rw [eq] at hp
    refine mem_iInter₂.mpr fun k _ => ?_
    change p ∈ (Subtype.val : S → Y) ⁻¹' W k
    rw [lift]
    exact mem_iInter.mp hp k
  · intro m n h p hp
    exact mem_iInter₂.mpr fun k hk => mem_iInter₂.mp hp k (le_trans hk h)
  · intro p hp h
    apply sub (a := (⟨p, hp⟩ : S))
    rw [eq]
    refine mem_iInter.mpr fun n => ?_
    rw [← lift]
    exact mem_iInter₂.mp (h n) n (mem_Iic.mpr le_rfl)

theorem miller_open (R : Set (Grid × Grid))
    (me : ∀ (i : ℕ) (F : Set (ℕ × ℕ)), F.Finite →
      IsMeagre ((Subtype.val : fixedDifference i F → Grid × Grid) ⁻¹' R)) :
    ∃ U : ℕ → Set (ℕ × ℕ) → ℕ → Set (Grid × Grid),
      (∀ i F n, IsOpen (U i F n)) ∧
      (∀ i F n, F.Finite →
        Dense ((Subtype.val : fixedDifference i F → Grid × Grid) ⁻¹' U i F n)) ∧
      (∀ i F, F.Finite → ∀ m n, m ≤ n → ∀ (p : Grid × Grid), p ∈ fixedDifference i F →
        p ∈ U i F n → p ∈ U i F m) ∧
      ∀ i F, F.Finite → ∀ (p : Grid × Grid), p ∈ fixedDifference i F →
        (∀ n, p ∈ U i F n) → p ∉ R := by
  let : PolishSpace Bool := inferInstance
  let : PolishSpace Cantor := PolishSpace.mk
  let : PolishSpace Grid := PolishSpace.mk
  let : ∀ i F, PolishSpace (fixedDifference i F) :=
    fun i F => (fixedDifference_closed i F).polishSpace
  let D (F : Set (ℕ × ℕ)) := {p | F.Finite ∧ p ∈ R}
  have small (i : ℕ) (F : Set (ℕ × ℕ)) :
      IsMeagre ((Subtype.val : fixedDifference i F → Grid × Grid) ⁻¹' D F) := by
    by_cases hf : F.Finite
    · exact (me i F hf).mono fun _ h => h.2
    · simpa [D, hf] using (IsMeagre.empty (X := fixedDifference i F))
  choose U op dense anti avoid using fun i F => ambient_opens (fixedDifference i F) (D F) (small i F)
  exact ⟨U, op, fun i F n _ => dense i F n, fun i F _ _ _ h _ _ hp => anti i F h hp,
    fun i F hf p hp hit hr => avoid i F p hp hit ⟨hf, hr⟩⟩

end InvariantsUniversality.ProductsAndOrbit931
