import SharpFoundationFormula
set_option autoImplicit false
set_option warningAsError true
open IU16410
namespace IU13B2.Dyadic.InternalTree.Loom

/-- Transport an actual, already set-coded evaluation of one term
relation across a transitive ground inclusion. This verifies Foundation
against *new* internal subsets in the extension, not only old subsets.
The evaluation graph is literally the image of the ground graph. -/
theorem sharp_ground_evaluation_preserved {V E : ZFCModel.{0}}
    (j : V.obj → E.obj)
    (members : ∀ a z, E.mem z (j a) ↔ ∃ x, V.mem x a ∧ j x = z)
    (old_mem : ∀ a b, E.mem (j a) (j b) ↔ V.mem a b)
    (old_ordered : ∀ a b, j (V.ordered a b) = E.ordered (j a) (j b))
    {D R f U : V.obj}
    (points : ∀ i, V.mem i D → ∃ x, V.mem x U ∧ V.atPair f i x)
    (relations : ∀ i x k y, V.mem i D → V.mem x U → V.atPair f i x →
        V.mem k D → V.mem y U → V.atPair f k y → V.atPair R k i → V.mem y x) :
    let s := push (j D) (fun _ => j R)
    (internalMinimalFormula 0 1).holds E.mem s := by
  intro s
  apply internal_minimal_verified
  change ∀ A, E.sub A (j D) → _
  have pairs (a x y : V.obj) : E.atPair (j a) (j x) (j y) ↔ V.atPair a x y := by
    change E.mem (E.ordered (j x) (j y)) (j a) ↔ V.mem (V.ordered x y) a
    rw [← old_ordered]
    exact old_mem _ _
  intro A hA
  refine ⟨j f,j U,?_,?_⟩
  · intro i hi
    obtain ⟨i',hi',rfl⟩ := (members _ _).mp (hA i hi)
    obtain ⟨x,hx,hfx⟩ := points i' hi'
    exact ⟨j x,(old_mem _ _).mpr hx,(pairs _ _ _).mpr hfx⟩
  · intro i x k y hi hx hfx hk hy hfy hr
    obtain ⟨i',hi',rfl⟩ := (members _ _).mp (hA i hi)
    obtain ⟨k',hk',rfl⟩ := (members _ _).mp (hA k hk)
    obtain ⟨x',hx',rfl⟩ := (members _ _).mp hx
    obtain ⟨y',hy',rfl⟩ := (members _ _).mp hy
    exact (old_mem _ _).mpr (relations i' x' k' y' hi' hx' ((pairs _ _ _).mp hfx)
      hk' hy' ((pairs _ _ _).mp hfy) ((pairs _ _ _).mp hr))

end IU13B2.Dyadic.InternalTree.Loom
