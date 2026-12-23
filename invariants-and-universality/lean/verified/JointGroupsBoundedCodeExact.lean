module
public import JointGroupsTableLowerExact
public import JointGroupsPrueferMatrixSizeExact
public import Mathlib.Algebra.Group.TransferInstance

@[expose] public section
open scoped Cardinal Classical commutatorElement
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

structure BoundedGroup (b : Cardinal.{u}) where
  verts : Set b.ord.ToType
  group : Group verts

def BoundedGroup.isClassTwo {b : Cardinal.{u}} (G : BoundedGroup b) : Prop :=
  letI := G.group
  ClassTwo G.verts

abbrev ClassTwoCode (b : Cardinal.{u}) := {G : BoundedGroup b // G.isClassTwo}

def BoundedGroup.derivedFits {b : Cardinal.{u}} (G : BoundedGroup b) (D : Type u) [Group D] : Prop :=
  letI := G.group
  ∃ f : commutator G.verts →* D, Function.Injective f

abbrev DerivedCode (D : Type u) [Group D] (b : Cardinal.{u}) :=
  {G : ClassTwoCode b // G.val.derivedFits D}

def BoundedGroup.receives {a b : Cardinal.{u}} (G : BoundedGroup a) (H : BoundedGroup b) : Prop :=
  letI := G.group
  letI := H.group
  ∃ f : G.verts →* H.verts, Function.Injective f

def groupCoverExternal {I : Type u} (J : ExceptionIdeal I) (D : Type u) [Group D]
    (a b : I → Cardinal.{u}) (q : Cardinal.{u}) : Prop :=
  JointCover J (fun i (G : DerivedCode D (a i)) (H : ClassTwoCode (b i)) => G.val.val.receives H.val) q

section Normalization
variable {G : Type u} [Group G] {b : Cardinal.{u}} (h : Cardinal.mk G ≤ b)

def normalGroup (G : Type u) [Group G] {b : Cardinal.{u}} (h : Cardinal.mk G ≤ b) : BoundedGroup b :=
  let f : G ↪ b.ord.ToType := Classical.choice
    ((Cardinal.le_def _ _).mp (h.trans_eq (Cardinal.mk_ord_toType b).symm))
  ⟨Set.range f,(Equiv.ofInjective f f.injective).symm.group⟩

def normalGroupIso :
    letI := (normalGroup G h).group
    G ≃* (normalGroup G h).verts :=
  let f : G ↪ b.ord.ToType := Classical.choice
    ((Cardinal.le_def _ _).mp (h.trans_eq (Cardinal.mk_ord_toType b).symm))
  let e := Equiv.ofInjective f f.injective
  letI := e.symm.group
  e.symm.mulEquiv.symm

theorem normalGroup_classTwo (hG : ClassTwo G) : (normalGroup G h).isClassTwo := by
  let : Group (normalGroup G h).verts := (normalGroup G h).group
  let e := normalGroupIso h
  intro x y z
  obtain ⟨x',rfl⟩ := e.surjective x
  obtain ⟨y',rfl⟩ := e.surjective y
  obtain ⟨z',rfl⟩ := e.surjective z
  rw [← map_commutatorElement e]
  exact (hG x' y' z').map e

theorem normalGroup_derivedFits {D : Type u} [Group D]
    (f : commutator G →* D) (hf : Function.Injective f) :
    (normalGroup G h).derivedFits D := by
  let : Group (normalGroup G h).verts := (normalGroup G h).group
  let e := (normalGroupIso h).symm
  have hRestr : ∀ x : commutator (normalGroup G h).verts, e x.val ∈ commutator G := by
    intro x
    rw [← map_commutator_of_surjective (f:=e.toMonoidHom) e.surjective]
    exact ⟨x.val,x.property,rfl⟩
  let g : commutator (normalGroup G h).verts →* commutator G :=
    (e.toMonoidHom.comp (commutator (normalGroup G h).verts).subtype).codRestrict _ hRestr
  exact ⟨f.comp g,hf.comp (fun _ _ h' => Subtype.ext (e.injective (congrArg Subtype.val h')))⟩
end Normalization

#print axioms normalGroup_derivedFits
end
end IU.Root.Ch17.JointGroups
