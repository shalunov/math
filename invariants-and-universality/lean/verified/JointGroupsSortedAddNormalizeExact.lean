module
public import JointGroupsSortedGeneratedNormalizeExact

@[expose] public section
open scoped Cardinal
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

def normalizedSortedAdd {P : SortedOperationSignature.{u}} {b : Cardinal.{u}}
    (X : P.sorts → Type u) [∀ s, AddCommGroup (X s)] (h : ∀ s, Cardinal.mk (X s) ≤ b)
    (op : ∀ f : P.Sym, MultilinearMap ℤ (fun i => X (P.input f i)) (X (P.output f))) :
    SortedAddCode P b :=
  letI : ∀ s, AddCommGroup (normalAnyAb (h s)).verts := fun s => (normalAnyAb (h s)).agroup
  ⟨fun s => normalAnyAb (h s),fun f => (normLinear (h (P.output f))).toLinearMap.compMultilinearMap
    ((op f).compLinearMap (fun i => (normLinear (h (P.input f i))).symm.toLinearMap))⟩

theorem into_normalizedSortedAdd {P : SortedOperationSignature.{u}} {a b : Cardinal.{u}}
    (A : SortedAddCode P a) (X : P.sorts → Type u) [∀ s, AddCommGroup (X s)] (h : ∀ s, Cardinal.mk (X s) ≤ b)
    (op : ∀ f : P.Sym, MultilinearMap ℤ (fun i => X (P.input f i)) (X (P.output f))) :
    letI : ∀ s, AddCommGroup (A.carrier s).verts := fun s => (A.carrier s).agroup
    ∀ (e : ∀ s, (A.carrier s).verts →ₗ[ℤ] X s),
      (∀ s, PureAddEmbedding (e s).toAddMonoidHom) →
      (∀ f x, op f (fun i => e (P.input f i) (x i)) = e (P.output f) (A.operate f x)) →
      SortedPureReceives A (normalizedSortedAdd X h op) := by
  intro e he hM
  let : ∀ s, AddCommGroup (A.carrier s).verts := fun s => (A.carrier s).agroup
  let : ∀ s, AddCommGroup (normalAnyAb (h s)).verts := fun s => (normalAnyAb (h s)).agroup
  let : ∀ s, AddCommGroup ((normalizedSortedAdd X h op).carrier s).verts :=
    fun s => ((normalizedSortedAdd X h op).carrier s).agroup
  let m (s : P.sorts) := (normLinear (h s)).toLinearMap.comp (e s)
  have hp (s : P.sorts) : PureAddEmbedding (m s).toAddMonoidHom :=
    (pureAddEmbedding_with_leftInverse (normLinear (h s)).toLinearMap.toAddMonoidHom
      (normLinear (h s)).symm.toLinearMap.toAddMonoidHom
      (normLinear (h s)).symm_apply_apply).comp (he s)
  refine ⟨m,hp,fun f x => ?_⟩
  change normLinear (h (P.output f)) (op f (fun i =>
      (normLinear (h (P.input f i))).symm (normLinear (h (P.input f i)) (e (P.input f i) (x i))))) =
    normLinear (h (P.output f)) (e (P.output f) (A.operate f x))
  simp only [LinearEquiv.symm_apply_apply,hM]

#print axioms into_normalizedSortedAdd
end
end IU.Root.Ch17.JointGroups
