module
public import JointGroupsSortedSignatureExact

@[expose] public section
open scoped Cardinal
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

def normalizedSetSort {X : Type u} {b : Cardinal.{u}} (h : Cardinal.mk X ≤ b) :
    Set b.ord.ToType :=
  Set.range (toOrdinalSlots h)

def normalizedSortIso {X : Type u} {b : Cardinal.{u}} (h : Cardinal.mk X ≤ b) :
    X ≃ normalizedSetSort h :=
  Equiv.ofInjective _ (toOrdinalSlots h).injective

def normalizedSortedSet {S : SortedOperationSignature.{u}} {b : Cardinal.{u}}
    (X : S.sorts → Type u) (nx : ∀ s, Nonempty (X s))
    (h : ∀ s, Cardinal.mk (X s) ≤ b)
    (op : ∀ f : S.Sym, (∀ i, X (S.input f i)) → X (S.output f)) :
    SortedSetCode S b :=
  ⟨fun s => normalizedSetSort (h s),fun s => by
    obtain ⟨x⟩ := nx s
    exact ⟨toOrdinalSlots (h s) x,⟨x,rfl⟩⟩,
    fun f x => normalizedSortIso (h (S.output f))
      (op f (fun i => (normalizedSortIso (h (S.input f i))).symm (x i)))⟩

theorem normalizedSortedSet_read {S : SortedOperationSignature.{u}} {a b : Cardinal.{u}}
    (X : S.sorts → Type u) (nx : ∀ s, Nonempty (X s))
    (h : ∀ s, Cardinal.mk (X s) ≤ a)
    (op : ∀ f : S.Sym, (∀ i, X (S.input f i)) → X (S.output f)) (H : SortedSetCode S b)
    (hr : SortedSetReceives (normalizedSortedSet X nx h op) H) :
    ∃ e : ∀ s, X s ↪ H.carrier s, ∀ f x,
      H.operate f (fun i => e (S.input f i) (x i)) = e (S.output f) (op f x) := by
  obtain ⟨e,he⟩ := hr
  let e' (s : S.sorts) := (normalizedSortIso (h s)).toEmbedding.trans (e s)
  refine ⟨e',fun f x => ?_⟩
  have hx := he f (fun i => normalizedSortIso (h (S.input f i)) (x i))
  change H.operate f (fun i => e' (S.input f i) (x i)) =
    e' (S.output f) (op f (fun i =>
      (normalizedSortIso (h (S.input f i))).symm (normalizedSortIso (h (S.input f i)) (x i)))) at hx
  simpa only [Equiv.symm_apply_apply] using hx

theorem into_normalizedSortedSet {S : SortedOperationSignature.{u}} {a b : Cardinal.{u}}
    (A : SortedSetCode S a) (X : S.sorts → Type u) (nx : ∀ s, Nonempty (X s))
    (h : ∀ s, Cardinal.mk (X s) ≤ b)
    (op : ∀ f : S.Sym, (∀ i, X (S.input f i)) → X (S.output f))
    (e : ∀ s, A.carrier s ↪ X s)
    (he : ∀ f x, op f (fun i => e (S.input f i) (x i)) = e (S.output f) (A.operate f x)) :
    SortedSetReceives A (normalizedSortedSet X nx h op) := by
  refine ⟨fun s => (e s).trans (normalizedSortIso (h s)).toEmbedding,fun f x => ?_⟩
  change normalizedSortIso (h (S.output f)) (op f (fun i =>
      (normalizedSortIso (h (S.input f i))).symm
        (normalizedSortIso (h (S.input f i)) (e (S.input f i) (x i))))) = _
  simp only [Equiv.symm_apply_apply,he]
  rfl

#print axioms normalizedSortedSet_read
#print axioms into_normalizedSortedSet
end
end IU.Root.Ch17.JointGroups
