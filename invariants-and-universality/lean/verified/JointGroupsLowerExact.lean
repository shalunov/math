module
public import JointGroupsExternalReadExact
public import JointGroupsCoherentCardinalityExact

@[expose] public section
open scoped Cardinal Classical
universe u
namespace IU.Root.Ch17.JointGroups

/-- The two lower comparisons of `cmp:thm:joint-groups`, with the
p-adic alphabet presented by its coherent residues. The arbitrary
class-two host class is allowed; the guest's derived group still
embeds in the prescribed receiver. All comparisons use one common
index ideal and the exact input budget. -/
theorem joint_groups_lower {I : Type u} (J : ExceptionIdeal I) {p : ℕ} (hp : 2 ≤ p)
    {D : Type u} [Group D] (e : Multiplicative (Pp p) →* D) (he : Function.Injective e)
    {a b : I → Cardinal.{u}} (ha : ∀ i, ℵ₀ ≤ a i) (hb : ∀ i, ℵ₀ ≤ b i)
    (q : Cardinal.{u}) (hH : groupCoverExternal J D a b q) :
    TableCover J (fun _ => ULift.{u} (CoherentScalars p)) a b q ∧
      TableCover J (fun _ => ULift.{u} Bool) a b q ∧ SetCover J (fun _ => RealAlphabet) a b q := by
  have hR := group_cover_reads_table (by omega : p ≠ 0) J ha hb e he q hH
  have hX : Cardinal.mk (ULift.{u} (CoherentScalars p)) = 2 ^ ℵ₀ := by
    rw [Cardinal.mk_uLift,mk_coherent_scalars hp,Cardinal.lift_power,Cardinal.lift_aleph0]
    simp
  exact ⟨hR,continuum_table_lower J ha hb (fun _ => hX) q hR⟩

#print axioms joint_groups_lower
end IU.Root.Ch17.JointGroups
