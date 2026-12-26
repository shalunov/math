import OrdinalFamilies1794

/-! Every arity uses the same transitive universe and the same internal
cardinals. All proper initial segments of the power ordinal are tested. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632
universe u
variable {B I : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}}
  {κ θ : Cardinal.{u}} {G : Generic M B}

variable [Nontrivial I] {X : I → Type u} {τ : Ordinal.{u}}

def FullFunctions (U a b p : SetObj.{u}) :=
  ∀ x ∈ U, (x ∈ p ↔ SetFunction a b x)
def FullSubsets (U a p : SetObj.{u}) :=
  ∀ x ∈ U, (x ∈ p ↔ x ⊆ a)

namespace Domains
variable (d : Domains G κ X) (w : WellFounded (@Belongs B _ M G))
  (r : Roster G ℵ₀) (s : Indexing G I κ τ)

structure AtLength (J : SetObj.{u}) : Prop where
  size : SetBijection (universeSet w) (collapse w (indexSet s)) J
  full : FullFunctions (universeSet w) (collapse w (indexSet s)) (collapse w d.rules)
    (collapse w (d.lists s))
  arrays : ∀ W ∈ universeSet w, SetFunction (collapse w (indexSet s)) (collapse w d.rules) W →
    ∃ L : Name B, ∃ ho : Own M L, In G L (banks B I κ τ) ∧
      W.Equiv (collapse w (value G _ ho)) ∧ d.Realizes s w r W L
  ordinalFull : ∃ p ∈ universeSet w, FullFunctions (universeSet w) J (collapse w d.rules) p
  represent : ∃ o : Length G τ, J.Equiv (collapse w (value G _ o.own)) ∧
    ∀ W ∈ universeSet w, SetFunction J (collapse w d.rules) W →
      ∃ L : Name B, Own M L ∧ Reads G (slots τ) L ∧
        (∀ i : τ.ToType, Has M i → Decoder G I κ (Raw.read L (key i))) ∧
        ∀ j : Trace M τ.ToType, ∀ t : I → Trace M (Color κ),
          ∃ D ∈ collapse w d.rules, ∃ y ∈ collapse w d.reals,
            pairSet (collapse w (address s o j)) D ∈ W ∧
            pairSet (collapse w (d.inputPoint t)) y ∈ D ∧
            evaluate G (Raw.read L (key j.val)) t = bitSet w r y
  ordinal : d.OrdinalUniversal w J ↔ d.UniversalIn w s
  byFamily : d.FamilyIn w J ↔ d.OrdinalUniversal w J
  sets : d.UniversalIn w s ↔ d.FamilyUniversal s
  ordinary : d.UniversalIn w s ↔ OrdinaryUniversal X G κ τ

structure Exact (Q T : SetObj.{u}) : Prop where
  axes : ∀ i, SetAtMost (universeSet w) (collapse w (d.axis i)) T
  faceDomain : FaceClosed M X
  arguments : FullFunctions (universeSet w) (collapse w d.positions) (collapse w d.alphabet)
    (collapse w d.args)
  allInputs : ∀ t : World G, Belongs t d.args ↔ ∃ u, t = d.inputPoint u
  decoderSet : FullFunctions (universeSet w) (collapse w d.args) (collapse w d.reals)
    (collapse w d.rules)
  tableSet : FullFunctions (universeSet w) (collapse w d.points) (collapse w d.reals)
    (collapse w d.outputs)
  labelSet : FullFunctions (universeSet w) (collapse w d.faces) (collapse w d.alphabet)
    (collapse w d.assignments)
  families : FullSubsets (universeSet w) (collapse w d.rules) (collapse w d.catalogue)
  upper : ∃ u : Indexing G I κ (2 ^ κ : Cardinal.{u}).ord,
    d.AtLength w r u Q ∧ d.UniversalIn w u ∧ d.FamilyUniversal u ∧
      d.OrdinalUniversal w Q ∧ d.FamilyIn w Q
  lower : ∀ J ∈ Q, ∃ (α : Ordinal.{u}) (u : Indexing G I κ α),
    d.AtLength w r u J ∧ ¬d.UniversalIn w u ∧ ¬d.FamilyUniversal u ∧
      ¬d.OrdinalUniversal w J ∧ ¬d.FamilyIn w J ∧
      (∀ W ∈ universeSet w, SetFunction J (collapse w d.rules) W →
        ∃ A ∈ collapse w d.outputs, ∀ i ∈ J, ∀ D ∈ collapse w d.rules, pairSet i D ∈ W →
          ∀ F ∈ collapse w d.assignments, ¬d.ReadsIn w D A F) ∧
      ∀ W ∈ universeSet w, SetFunction (collapse w (indexSet u)) (collapse w d.rules) W →
        ∃ A ∈ collapse w d.outputs, ∀ j : Trace M α.ToType, ∀ F ∈ collapse w d.assignments,
          ¬d.RunsIn w u W A F j

theorem atLength [Fintype I] (k : Kuratowski G d.frame.laws.pairs)
    (hj : Joins G d.frame.laws.pairs) (im : Images G d.frame.laws.pairs) (o : Length G τ)
    {J : SetObj.{u}} (ej : J.Equiv (collapse w (value G _ o.own))) :
    d.AtLength w r s J := by
  have h := set_bijection w d.frame.ext k _ _ (index_size d.frame s o)
  have e := d.universal_iff w s k
  refine ⟨?_,collapse_space w d.frame.ext k (d.lists_spec s),d.realize s w r k,
    ?_,⟨o,ej,d.realize_ordinal s o w k hj ej r⟩,d.ordinal_iff s o w k hj ej,
    d.familyIn_iff o w k ej im,
    e.trans (d.family_iff s im).symm,e.trans ((d.world_iff s).trans
      (ordinary_iff X d.closed d.frame.sound _).symm)⟩
  · simpa only [SetBijection,SetFunction,PSet.Mem.congr_right ej] using h
  · obtain ⟨_,_,p,_,_,hp,_⟩ := d.frame.laws.full (value G _ o.own) d.rules
    refine ⟨_,inUniverse w p,?_⟩
    simpa only [FullFunctions,SetFunction,PSet.Mem.congr_right ej] using
      collapse_space w d.frame.ext k hp

theorem exact [Fintype I] (k : Kuratowski G d.frame.laws.pairs)
    (hj : Joins G d.frame.laws.pairs) (im : Images G d.frame.laws.pairs) (ht : Own M (ord B θ))
    (hq : Own M (ord B (2 ^ κ))) (rq : Roster G (2 ^ κ))
    (hc : FaceClosed M X) (hn : FaceNumber G κ θ X)
    (u : Indexing G I κ (2 ^ κ : Cardinal.{u}).ord)
    (o : Length G (2 ^ κ : Cardinal.{u}).ord)
    (hlo : ∀ j : Color (2 ^ κ), Has M j →
      Indexing G I κ j.toOrd.val ∧ Length G j.toOrd.val) :
    d.Exact w r (collapse w (value G _ hq)) (collapse w (value G _ ht)) := by
  obtain ⟨s₁,s₂,s₃,s₄,_,s₅⟩ := d.spaces u
  have e := d.frame.ext
  have up := (d.world_iff u).mpr hn.upper
  have top := d.atLength w r u k hj im o (PSet.Equiv.refl _)
  have yes := top.ordinal.mpr ((d.universal_iff w u k).mpr up)
  refine ⟨fun i => (setAtMost_iff w e k _ _).mpr
    ((atMost_iff _ (d.axes i).named ht).mpr (hn.axes i)),hc,collapse_space w e k s₁,
    d.all_inputs,collapse_space w e k s₂,collapse_space w e k s₃,collapse_space w e k s₄,
    collapse_power w e s₅,⟨u,top,
      (d.universal_iff w u k).mpr up,(d.family_iff u im).mpr up,yes,top.byFamily.mpr yes⟩,?_⟩
  intro J hJ
  obtain ⟨x,hx,ex⟩ := (collapse_mem w _ _).mp hJ
  induction x using Quotient.inductionOn with
  | _ a =>
    obtain ⟨j,hjval⟩ := (rq.2 _ a.property).mp hx
    obtain ⟨s,os⟩ := hlo _ j.property
    have ej : J.Equiv (collapse w (value G _ os.own)) :=
      ex.trans ((collapse_eq w e _ _).mpr (value_eq.mpr hjval))
    have stage := d.atLength w r s k hj im os ej
    have no : ¬ d.WorldUniversal s := fun h => hn.lower _ j.property ((d.world_iff s).mp h)
    have no' : ¬ d.UniversalIn w s := fun h => no ((d.universal_iff w s k).mp h)
    have fail : ¬ d.OrdinalUniversal w J := fun h => no' (stage.ordinal.mp h)
    refine ⟨_,s,stage,no',fun h => no' (stage.sets.mpr h),fail,fun h => fail (stage.byFamily.mp h),
      fun W hw hg => ?_,fun W hw hg => ?_⟩
    · by_contra! hh
      exact fail ⟨W,hw,hg,hh⟩
    by_contra! hh
    exact no' ⟨W,hw,hg,hh⟩

end Domains

end IU1794.Extension.Internal
end
