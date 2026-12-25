import IU1853OpenFailure

open Set Function TopologicalSpace MeasureTheory

namespace InvariantsUniversality.Return.CountableSeparation.Milliken

attribute [local instance] approximationTopology

/-- If each of the three fibres is Ramsey, the empty stem lets us
thin away the first two colours unless a constant subtree has
already occurred. The last remaining colour is then forced. -/
theorem nonramsey_colour_fiber (c : (BinNode → Bool) → Option Bool)
    (h : ∀ φ, StrongBinary φ → ∃ τ, StrongBinary τ ∧ range τ ⊆ range φ ∧
      c (strongTreeBits τ) ≠ c (strongTreeBits φ)) :
    ∃ b : Option Bool, ¬ TreeRamsey {V : Tree | c (strongTreeBits V.val) = b} := by
  classical
  let col (V : Tree) := c (strongTreeBits V.val)
  have different (W : Tree) : ∃ V, Subtree V W ∧ col V ≠ col W := by
    obtain ⟨τ,hτ,hs,hne⟩ := h W.val W.property
    exact ⟨⟨τ,hτ⟩,hs,hne⟩
  have emptyStem {V W : Tree} (hs : Subtree V W) : Refines 0 V W :=
    ⟨hs,fun _ hx => (Nat.not_lt_zero _ hx).elim⟩
  by_contra hn
  have avoid (T : Tree) (b : Option Bool) :
      ∃ W, Subtree W T ∧ ∀ V, Subtree V W → col V ≠ b := by
    have hr : TreeRamsey {V : Tree | col V = b} := not_not.1 (fun hb => hn ⟨b,hb⟩)
    obtain ⟨W,⟨_,hw⟩ | ⟨hs,hw⟩⟩ := hr 0 T
    · obtain ⟨V,hv,hne⟩ := different W
      have hV : col V = b := hw V (emptyStem hv)
      have hW : col W = b := hw W (emptyStem subset_rfl)
      exact (hne (hV.trans hW.symm)).elim
    · exact ⟨W,hs.1,fun V hv => hw V (emptyStem hv)⟩
  let full : Tree := ⟨id,injective_id,fun _ _ _ h => h,id,strictMono_id,fun _ => rfl⟩
  obtain ⟨S,_,h₀⟩ := avoid full none
  obtain ⟨W,hWS,h₁⟩ := avoid S (some false)
  have last (V : Tree) (hv : Subtree V W) : col V = some true := by
    cases he : col V with
    | none => exact (h₀ V (hv.trans hWS) he).elim
    | some b =>
      cases b
      · exact (h₁ V hv he).elim
      · rfl
  obtain ⟨V,hV,hne⟩ := different W
  exact hne ((last V hV).trans (last W subset_rfl).symm)

/-- The failing fibre is Borel in the actual approximation topology. -/
theorem bad_fiber_of_three_colour (c : (BinNode → Bool) → Option Bool)
    (hm : @Measurable (BinNode → Bool) (Option Bool) _ ⊤ c)
    (h : ∀ φ, StrongBinary φ → ∃ τ, StrongBinary τ ∧ range τ ⊆ range φ ∧
      c (strongTreeBits τ) ≠ c (strongTreeBits φ)) :
    ∃ O : Set Tree, @MeasurableSet Tree (borel Tree) O ∧ ¬ TreeRamsey O := by
  obtain ⟨b,hb⟩ := nonramsey_colour_fiber c h
  refine ⟨{V : Tree | c (strongTreeBits V.val) = b},?_,hb⟩
  exact (hm.comp measurable_strongTreeBits) (t := {b}) MeasurableSpace.measurableSet_top

#print axioms nonramsey_colour_fiber
#print axioms bad_fiber_of_three_colour

end InvariantsUniversality.Return.CountableSeparation.Milliken
