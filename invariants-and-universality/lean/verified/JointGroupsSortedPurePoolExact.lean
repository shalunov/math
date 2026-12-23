module
public import JointGroupsSortedAddNormalizeExact
public import UniformArrayCoreExact

@[expose] public section
open scoped Cardinal Classical
universe u
namespace IU.Root.Ch17.JointGroups
open IU.Root.Packing
noncomputable section

section Pool
variable {P : SortedOperationSignature.{u}} {b : Cardinal.{u}} {I : Type u} (H : I → SortedAddCode P b)
local instance purePoolFactorGroup (i : I) (s : P.sorts) : AddCommGroup ((H i).carrier s).verts := ((H i).carrier s).agroup

abbrev purePoolAxis (s : P.sorts) := ∀ i, ((H i).carrier s).verts

theorem poolAxis_card (s : P.sorts) : Cardinal.mk (purePoolAxis H s) ≤ b ^ Cardinal.mk I := by
  let e (x : purePoolAxis H s) : I → Slot b := fun i => (x i).val
  have he : Function.Injective e := fun _ _ h => funext (fun i => Subtype.ext (congrFun h i))
  apply (Cardinal.mk_le_of_injective he).trans
  rw [Cardinal.mk_arrow,Cardinal.lift_id,Cardinal.lift_id,Cardinal.mk_ord_toType]

def poolOperation (f : P.Sym) :
    MultilinearMap ℤ (fun j => purePoolAxis H (P.input f j)) (purePoolAxis H (P.output f)) :=
  MultilinearMap.pi (fun i =>
    ((H i).operate f).compLinearMap (fun _ => LinearMap.proj i))

theorem pool_single_matches (i : I) (f : P.Sym) (x : ∀ j, ((H i).carrier (P.input f j)).verts) :
    poolOperation H f (fun j => Pi.single (M:=fun l => ((H l).carrier (P.input f j)).verts) i (x j)) = Pi.single (M:=fun l => ((H l).carrier (P.output f)).verts) i ((H i).operate f x) := by
  funext k
  by_cases he : k = i
  · subst k
    change (H i).operate f (fun j => Pi.single (M:=fun l => ((H l).carrier (P.input f j)).verts) i (x j) i) = Pi.single (M:=fun l => ((H l).carrier (P.output f)).verts) i ((H i).operate f x) i
    simp only [Pi.single_eq_same]
  · change (H k).operate f (fun j => Pi.single (M:=fun l => ((H l).carrier (P.input f j)).verts) i (x j) k) = Pi.single (M:=fun l => ((H l).carrier (P.output f)).verts) i ((H i).operate f x) k
    rw [Pi.single_eq_of_ne he]
    exact ((H k).operate f).map_coord_zero (⟨0,P.positive f⟩ : Fin (P.arity f))
      (Pi.single_eq_of_ne he _)

def poolProductCode : SortedAddCode P (b ^ Cardinal.mk I) :=
  normalizedSortedAdd (purePoolAxis H) (poolAxis_card H) (poolOperation H)

def poolTaggedPoint (i : I) (s : P.sorts) (x : ((H i).carrier s).verts) : RawSortedPoint (poolProductCode H) :=
  letI : AddCommGroup (normalAnyAb (poolAxis_card H s)).verts := (normalAnyAb _).agroup
  ⟨s,normLinear (poolAxis_card H s) (Pi.single i x)⟩

def poolSeedSet : Set (RawSortedPoint (poolProductCode H)) :=
  Set.range (fun p : Σ i : I, Σ s : P.sorts, ((H i).carrier s).verts => poolTaggedPoint H p.1 p.2.1 p.2.2)

theorem poolSeedSet_card (hb : ℵ₀ ≤ b) (hI : Cardinal.mk I ≤ b) [Countable P.sorts] :
    Cardinal.mk (poolSeedSet H) ≤ b := by
  have hS : Cardinal.mk P.sorts ≤ b := Cardinal.mk_le_aleph0.trans hb
  let e (p : Σ i : I, Σ s : P.sorts, ((H i).carrier s).verts) : Slot b × Slot b × Slot b :=
    (toOrdinalSlots hI p.1,toOrdinalSlots hS p.2.1,p.2.2.val)
  have he : Function.Injective e := by
    intro x y h
    obtain ⟨i,s,x⟩ := x
    obtain ⟨j,t,y⟩ := y
    have hij := (toOrdinalSlots hI).injective (congrArg Prod.fst h)
    change i = j at hij
    subst j
    have hs := (toOrdinalSlots hS).injective (congrArg (fun p => p.2.1) h)
    change s = t at hs
    subst t
    exact congrArg (fun z => (⟨i,s,z⟩ : Σ i : I, Σ s : P.sorts, ((H i).carrier s).verts))
      (Subtype.ext (congrArg (fun p => p.2.2) h))
  exact Cardinal.mk_range_le.trans ((Cardinal.mk_le_of_injective he).trans
    (slot_card_pair hb (Cardinal.mk_ord_toType b).le
      (slot_card_pair hb (Cardinal.mk_ord_toType b).le (Cardinal.mk_ord_toType b).le)))

def poolDefault [Nonempty P.sorts] : RawSortedPoint (poolProductCode H) :=
  let s := Classical.choice (inferInstance : Nonempty P.sorts)
  letI := ((poolProductCode H).carrier s).agroup
  ⟨s,0⟩

def poolSortedPureHost (hb : ℵ₀ ≤ b) (hI : Cardinal.mk I ≤ b)
    [Countable P.sorts] [Countable P.Sym] [Nonempty P.sorts] : SortedAddCode P b :=
  normalizedGeneratedCode hb (poolProductCode H) (poolDefault H) (poolSeedSet H) (poolSeedSet_card H hb hI)

theorem poolSortedPureHost_receives (hb : ℵ₀ ≤ b) (hI : Cardinal.mk I ≤ b)
    [Countable P.sorts] [Countable P.Sym] [Nonempty P.sorts] (i : I) :
    SortedPureReceives (H i) (poolSortedPureHost H hb hI) := by
  let : ∀ s, AddCommGroup (normalAnyAb (poolAxis_card H s)).verts := fun s => (normalAnyAb _).agroup
  let : ∀ s, AddCommGroup ((poolProductCode H).carrier s).verts := fun s => ((poolProductCode H).carrier s).agroup
  let e (s : P.sorts) := (normLinear (poolAxis_card H s)).toLinearMap.comp
    (LinearMap.single ℤ (fun i => ((H i).carrier s).verts) i)
  have hp (s : P.sorts) : PureAddEmbedding (e s).toAddMonoidHom := by
    let inv := ((LinearMap.proj (R:=ℤ) (φ:=fun i => ((H i).carrier s).verts) i).comp
      (normLinear (poolAxis_card H s)).symm.toLinearMap).toAddMonoidHom
    apply pureAddEmbedding_with_leftInverse (e s).toAddMonoidHom inv
    intro x
    change (normLinear (poolAxis_card H s)).symm (normLinear (poolAxis_card H s)
      (Pi.single (M:=fun k => ((H k).carrier s).verts) i x)) i = x
    simp only [LinearEquiv.symm_apply_apply,Pi.single_eq_same]
  have hm (f : P.Sym) (x : ∀ j, ((H i).carrier (P.input f j)).verts) :
      (poolProductCode H).operate f (fun j => e (P.input f j) (x j)) =
        e (P.output f) ((H i).operate f x) := by
    change normLinear (poolAxis_card H (P.output f)) (poolOperation H f (fun j =>
      (normLinear (poolAxis_card H (P.input f j))).symm
        (normLinear (poolAxis_card H (P.input f j)) (Pi.single (M:=fun l => ((H l).carrier (P.input f j)).verts) i (x j))))) = _
    simp only [LinearEquiv.symm_apply_apply,pool_single_matches]
    rfl
  apply pure_guest_into_generated_code hb (poolProductCode H) (poolDefault H) (poolSeedSet H) (poolSeedSet_card H hb hI)
    (H i) e hp hm
  intro s x
  exact ⟨⟨i,s,x⟩,rfl⟩
end Pool

theorem SortedPureReceives.comp {P : SortedOperationSignature.{u}} {a b c : Cardinal.{u}}
    {A : SortedAddCode P a} {B : SortedAddCode P b} {C : SortedAddCode P c}
    (h2 : SortedPureReceives B C) (h1 : SortedPureReceives A B) : SortedPureReceives A C := by
  let : ∀ s, AddCommGroup (A.carrier s).verts := fun s => (A.carrier s).agroup
  let : ∀ s, AddCommGroup (B.carrier s).verts := fun s => (B.carrier s).agroup
  let : ∀ s, AddCommGroup (C.carrier s).verts := fun s => (C.carrier s).agroup
  obtain ⟨e,he,hm⟩ := h1
  obtain ⟨f,hf,hn⟩ := h2
  refine ⟨fun s => (f s).comp (e s),fun s => (hf s).comp (he s),fun g x => ?_⟩
  change C.operate g (fun i => f (P.input g i) (e (P.input g i) (x i))) =
    f (P.output g) (e (P.output g) (A.operate g x))
  rw [hn,hm]

#print axioms poolSortedPureHost_receives
end
end IU.Root.Ch17.JointGroups
