module
public import JointGroupsWreathReceivingExact

@[expose] public section

universe u
open scoped Cardinal
open IU.Root.Ch17.JointGroups

namespace InvariantsUniversality.CohenSpectrum

/-- Use the published multiplication-table codes with the full family of
bounded groups. Normalization followed by the chosen representative's
isomorphism gives an actual injective homomorphism for each guest. -/
theorem tableCover {a : Cardinal.{u}} (ha : ℵ₀ ≤ a) :
    ∃ (I : Type u) (H : I → Type u) (inst : ∀ i, Group (H i)), letI := inst
      #I ≤ 2 ^ a ∧ (∀ i, #(H i) ≤ a) ∧
        ∀ (S : Type u) [Group S], #S ≤ a →
          ∃ (i : I) (f : S →* H i), Function.Injective f := by
  let F : Set (BoundedGroup a) := Set.univ
  let R (c : QuotientCodeRange F) := (quotientCodeRepresentative c).val
  refine ⟨QuotientCodeRange F, fun c => (R c).verts, fun c => (R c).group,
    quotientCodeRange_card ha, fun c => bounded_group_carrier_le (R c), ?_⟩
  intro S g hS
  let V : F := ⟨normalGroup S hS, Set.mem_univ _⟩
  let c := quotientCodeIndex V
  let _ : Group V.val.verts := V.val.group
  let _ : Group (R c).verts := (R c).group
  obtain ⟨e⟩ := quotientCodeRepresentative_isom V
  let j := (normalGroupIso hS).trans e
  exact ⟨c, j.toMonoidHom, j.injective⟩

#print axioms tableCover

end InvariantsUniversality.CohenSpectrum
