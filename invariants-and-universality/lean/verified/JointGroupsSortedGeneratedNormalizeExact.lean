module
public import JointGroupsSortedGeneratedExact

@[expose] public section
open scoped Cardinal
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

theorem PureAddEmbedding.comp {A B C : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    {f : A →+ B} {g : B →+ C} (hg : PureAddEmbedding g) (hf : PureAddEmbedding f) :
    PureAddEmbedding (g.comp f) := by
  refine ⟨hg.1.comp hf.1,fun m n M c h => ?_⟩
  exact hf.2 m n M c (hg.2 m n M (f ∘ c) h)

section Normalize
variable {P : SortedOperationSignature.{u}} [Countable P.sorts] [Countable P.Sym]
variable {b c : Cardinal.{u}} (hb : ℵ₀ ≤ b) (H : SortedAddCode P c)
local instance genCodeOriginalGroup (s : P.sorts) : AddCommGroup (H.carrier s).verts := (H.carrier s).agroup
variable (q : RawSortedPoint H) (K : Set (RawSortedPoint H)) (hK : Cardinal.mk K ≤ b)

def normalizedGeneratedCode : SortedAddCode P b :=
  let hs := generatedSortGroup_card H hb q K hK
  letI : ∀ s, AddCommGroup (normalAnyAb (hs s)).verts := fun s => (normalAnyAb (hs s)).agroup
  ⟨fun s => normalAnyAb (hs s),fun f =>
    (normLinear (hs (P.output f))).toLinearMap.compMultilinearMap
      ((generatedSortedOp H q K f).compLinearMap
        (fun i => (normLinear (hs (P.input f i))).symm.toLinearMap))⟩

theorem pure_guest_into_generated_code {a : Cardinal.{u}} (A : SortedAddCode P a) :
    letI : ∀ s, AddCommGroup (A.carrier s).verts := fun s => (A.carrier s).agroup
    ∀ (e : ∀ s, (A.carrier s).verts →ₗ[ℤ] (H.carrier s).verts),
      (∀ s, PureAddEmbedding (e s).toAddMonoidHom) →
      (∀ f x, H.operate f (fun i => e (P.input f i) (x i)) = e (P.output f) (A.operate f x)) →
      (∀ s x, (⟨s,e s x⟩ : RawSortedPoint H) ∈ K) →
      SortedPureReceives A (normalizedGeneratedCode hb H q K hK) := by
  intro e he hM hB
  let : ∀ s, AddCommGroup (A.carrier s).verts := fun s => (A.carrier s).agroup
  let hs := generatedSortGroup_card H hb q K hK
  let : ∀ s, AddCommGroup (normalAnyAb (hs s)).verts := fun s => (normalAnyAb (hs s)).agroup
  let : ∀ s, AddCommGroup ((normalizedGeneratedCode hb H q K hK).carrier s).verts :=
    fun s => ((normalizedGeneratedCode hb H q K hK).carrier s).agroup
  have hIn (s : P.sorts) (x : (A.carrier s).verts) : e s x ∈ generatedSortGroup H q K s :=
    (generatedSortGroup_iff H q K s _).mpr (finitelyGeneratedSubstructure_contains _ _ _ (hB s x))
  let g (s : P.sorts) : (A.carrier s).verts →ₗ[ℤ] generatedSortGroup H q K s :=
    ((e s).toAddMonoidHom.codRestrict _ (hIn s)).toIntLinearMap
  have hg (s : P.sorts) : PureAddEmbedding (g s).toAddMonoidHom :=
    (he s).restrict_codomain _ (hIn s)
  let l (s : P.sorts) := (normLinear (hs s)).toLinearMap.comp (g s)
  have hl (s : P.sorts) : PureAddEmbedding (l s).toAddMonoidHom :=
    (pureAddEmbedding_with_leftInverse (normLinear (hs s)).toLinearMap.toAddMonoidHom
      (normLinear (hs s)).symm.toLinearMap.toAddMonoidHom
      (normLinear (hs s)).symm_apply_apply).comp (hg s)
  refine ⟨l,hl,fun f x => ?_⟩
  change normLinear (hs (P.output f)) (generatedSortedOp H q K f (fun i =>
      (normLinear (hs (P.input f i))).symm (normLinear (hs (P.input f i)) (g (P.input f i) (x i))))) =
    normLinear (hs (P.output f)) (g (P.output f) (A.operate f x))
  simp only [LinearEquiv.symm_apply_apply]
  apply congrArg (normLinear (hs (P.output f)))
  apply Subtype.ext
  exact hM f x
end Normalize

#print axioms pure_guest_into_generated_code
end
end IU.Root.Ch17.JointGroups
