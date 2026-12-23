module
public import JointGroupsArbitraryCyclicStagesExact
public import JointGroupsTemporaryGroupExact
public import JointGroupsUpperBudgetExact

@[expose] public section
open scoped Cardinal
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

theorem arbitrary_guest_receiving_request {D : Type u} [AddCommGroup D] [DivisibleBy D ℤ]
    {a b : Cardinal.{u}} (ha : ℵ₀ ≤ a) (hb : ℵ₀ ≤ b) (hab : a ≤ b)
    (hd : Cardinal.mk D ≤ 2 ^ ℵ₀) (code : D → Bits.{u}) (read : Bits.{u} → D)
    (hcr : Function.LeftInverse read code) (G : DerivedCode (Multiplicative D) a) :
    ∃ A : TableCode (ULift.{u} Bool) a, ∀ H : TableCode (ULift.{u} Bool) b, TableReceives A H →
      G.val.val.receives (tableTensorGroupCode hb hd H read).val.val := by
  let : Group G.val.val.verts := G.val.val.group
  let : CommGroup (CenterQuotient G.val.val.verts) := centerQuotientCommGroup G.val.property
  have hQ : Cardinal.mk (Additive (CenterQuotient G.val.val.verts)) ≤ a :=
    (Cardinal.mk_le_of_surjective (QuotientGroup.mk'_surjective (Subgroup.center G.val.val.verts))).trans
      (guest_size_of_boundedCode G.val.val)
  obtain ⟨S,⟨Q⟩⟩ := abelian_has_cyclic_stages ha hQ
  exact temporary_group_of_cyclic_stages ha hb hab hd code read hcr G ⟨S,Q⟩

theorem joint_groups_upper {I : Type u} (J : ExceptionIdeal I) {D : Type u}
    [AddCommGroup D] [DivisibleBy D ℤ] (hd : Cardinal.mk D ≤ 2 ^ ℵ₀)
    {a b : I → Cardinal.{u}} (ha : ∀ i, ℵ₀ ≤ a i) (hb : ∀ i, ℵ₀ ≤ b i) (hab : ∀ i, a i ≤ b i)
    {p m : Cardinal.{u}} (hB : TableCover J (fun _ => ULift.{u} Bool) a b p)
    (hM : SetCover J (fun i => ((b i) ^ (ℵ₀ : Cardinal.{u})).ord.ToType) a b m) :
    groupCoverInternal J (Multiplicative D) a b (max p m) := by
  obtain ⟨code,read,hcr⟩ := bits_retract hd
  choose ask hAsk using fun i (G : DerivedCode (Multiplicative D) (a i)) =>
    arbitrary_guest_receiving_request (ha i) (hb i) (hab i) hd code read hcr G
  exact joint_group_upper_from_receivers J hb ask (fun i F => tableTensorGroupCode (hb i) hd F read)
    hAsk hB hM

#print axioms arbitrary_guest_receiving_request
#print axioms joint_groups_upper
end
end IU.Root.Ch17.JointGroups
