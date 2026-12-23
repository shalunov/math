module
public import JointGroupsAlternatingCodesExact
public import JointGroupsCommonPureInjectiveExact

@[expose] public section
open scoped Cardinal
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

structure SortedOperationSignature where
  sorts : Type u
  Sym : Type u
  arity : Sym → ℕ
  positive : ∀ a, 0 < arity a
  input : (a : Sym) → Fin (arity a) → sorts
  output : Sym → sorts

structure SortedSetCode (S : SortedOperationSignature.{u}) (a : Cardinal.{u}) where
  carrier : S.sorts → Set a.ord.ToType
  nonempty : ∀ s, (carrier s).Nonempty
  operate : ∀ f : S.Sym, (∀ i, carrier (S.input f i)) → carrier (S.output f)

structure SortedAddCode (S : SortedOperationSignature.{u}) (a : Cardinal.{u}) where
  carrier : S.sorts → AbCode a
  operate :
    letI : ∀ s, AddCommGroup (carrier s).verts := fun s => (carrier s).agroup
    ∀ f : S.Sym, MultilinearMap ℤ (fun i => (carrier (S.input f i)).verts) (carrier (S.output f)).verts

def SortedSetReceives {S : SortedOperationSignature.{u}} {a b : Cardinal.{u}}
    (A : SortedSetCode S a) (H : SortedSetCode S b) : Prop :=
  ∃ e : ∀ s, A.carrier s ↪ H.carrier s, ∀ f x,
    H.operate f (fun i => e (S.input f i) (x i)) = e (S.output f) (A.operate f x)

def SortedOrdinaryReceives {S : SortedOperationSignature.{u}} {a b : Cardinal.{u}}
    (A : SortedAddCode S a) (H : SortedAddCode S b) : Prop :=
  letI : ∀ s, AddCommGroup (A.carrier s).verts := fun s => (A.carrier s).agroup
  letI : ∀ s, AddCommGroup (H.carrier s).verts := fun s => (H.carrier s).agroup
  ∃ e : ∀ s, (A.carrier s).verts →ₗ[ℤ] (H.carrier s).verts,
    (∀ s, Function.Injective (e s)) ∧ ∀ f x,
    H.operate f (fun i => e (S.input f i) (x i)) = e (S.output f) (A.operate f x)

def SortedPureReceives {S : SortedOperationSignature.{u}} {a b : Cardinal.{u}}
    (A : SortedAddCode S a) (H : SortedAddCode S b) : Prop :=
  letI : ∀ s, AddCommGroup (A.carrier s).verts := fun s => (A.carrier s).agroup
  letI : ∀ s, AddCommGroup (H.carrier s).verts := fun s => (H.carrier s).agroup
  ∃ e : ∀ s, (A.carrier s).verts →ₗ[ℤ] (H.carrier s).verts,
    (∀ s, PureAddEmbedding (e s).toAddMonoidHom) ∧ ∀ f x,
    H.operate f (fun i => e (S.input f i) (x i)) = e (S.output f) (A.operate f x)

theorem SortedPureReceives.toOrdinary {S : SortedOperationSignature.{u}} {a b : Cardinal.{u}}
    {A : SortedAddCode S a} {H : SortedAddCode S b} (h : SortedPureReceives A H) :
    SortedOrdinaryReceives A H := by
  obtain ⟨e,he,hM⟩ := h
  exact ⟨e,fun s => (he s).1,hM⟩

def SortedAddCode.forget {S : SortedOperationSignature.{u}} {a : Cardinal.{u}}
    (A : SortedAddCode S a) : SortedSetCode S a :=
  letI : ∀ s, AddCommGroup (A.carrier s).verts := fun s => (A.carrier s).agroup
  ⟨fun s => (A.carrier s).verts,fun s => ⟨(0 : (A.carrier s).verts).val,Subtype.property _⟩,
    fun f x => A.operate f x⟩

def SortedSetCover (S : SortedOperationSignature.{u}) (a b q : Cardinal.{u}) : Prop :=
  CofinalAt (SortedSetReceives (S:=S) (a:=a) (b:=b)) q

def SortedOrdinaryCover (S : SortedOperationSignature.{u}) (a b q : Cardinal.{u}) : Prop :=
  CofinalAt (SortedOrdinaryReceives (S:=S) (a:=a) (b:=b)) q

def SortedPureCover (S : SortedOperationSignature.{u}) (a b q : Cardinal.{u}) : Prop :=
  CofinalAt (SortedPureReceives (S:=S) (a:=a) (b:=b)) q

end
end IU.Root.Ch17.JointGroups
