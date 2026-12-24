import IUClosedBankCategoryStock

namespace InvariantsUniversality.MarkedFreeze.TailTurbulence
open Set Filter Function Topology TopologicalSpace MeasureTheory
open scoped Classical Topology
noncomputable section
universe u v

theorem nonmeagre_pair_of_countable_named_classes {X : Type u} [TopologicalSpace X]
    [BaireSpace X] [BaireSpace (X×X)] {Y : Type v}
    (H : Setoid Y) (f : X→Y) (c : ℕ→Y)
    {O : Set X} (oO : IsOpen O) (nO : O.Nonempty)
    (hCov : ∀ x∈O,∃ n,H (c n) (f x))
    (hBP : ∀ n,BaireMeasurableSet {x | H (c n) (f x)}) :
    ¬IsMeagre ({p : X×X | H (f p.1) (f p.2)}∩O×ˢO) := by
  let A (n : ℕ) : Set X := {x | H (c n) (f x)}∩O
  have hn : ∃ n,¬IsMeagre (A n) := by
    by_contra! h
    apply not_isMeagre_of_isOpen oO nO
    apply (isMeagre_iUnion h).mono
    intro x hx
    obtain ⟨n,hn⟩ := hCov x hx
    exact mem_iUnion.mpr ⟨n,hn,hx⟩
  obtain ⟨n,hn⟩ := hn
  obtain ⟨V,oV,hV⟩ := ((hBP n).inter oO.baireMeasurableSet).residualEq_isOpen
  have r : ∀ᵇ x : X,x∈A n ↔ x∈V := eventuallyEqSet_iff.mp hV
  have nV : V.Nonempty := by
    by_contra h
    have he : V=∅ := not_nonempty_iff_eq_empty.mp h
    apply hn
    change (A n)ᶜ ∈ residual _
    exact r.mono (fun x hx hxA =>notMem_empty x (he ▸ hx.mp hxA))
  have r₁ := (tendsto_residual_of_isOpenMap (continuous_fst (X:=X) (Y:=X)) isOpenMap_fst).eventually r
  have r₂ := (tendsto_residual_of_isOpenMap (continuous_snd (X:=X) (Y:=X)) isOpenMap_snd).eventually r
  intro h
  obtain ⟨p,hp,⟨h₁,h₂⟩,hnot⟩ := (dense_of_mem_residual (inter_mem (inter_mem r₁ r₂) h)).inter_open_nonempty
    (V×ˢV) (oV.prod oV) (nV.prod nV)
  have e₁ : p.1∈A n := h₁.mpr hp.1
  have e₂ : p.2∈A n := h₂.mpr hp.2
  exact hnot ⟨H.trans (H.symm e₁.1) e₂.1,e₁.2,e₂.2⟩

end
end InvariantsUniversality.MarkedFreeze.TailTurbulence

#print axioms InvariantsUniversality.MarkedFreeze.TailTurbulence.nonmeagre_pair_of_countable_named_classes
