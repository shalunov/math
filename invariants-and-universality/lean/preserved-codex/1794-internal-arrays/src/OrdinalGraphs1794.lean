import WorldReindex1794

/-! Actual ordinal-indexed decoder graphs and the generic API's keyed
lists give the same rows. Both conversions are internal. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632
universe u
variable {B I : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}}
  {κ θ : Cardinal.{u}} {G : Generic M B}


variable [Nontrivial I] {X : I → Type u} {τ : Ordinal.{u}}

namespace Domains
variable (d : Domains G κ X) (s : Indexing G I κ τ) (o : Length G τ)
  (w : WellFounded (@Belongs B _ M G)) (k : Kuratowski G d.frame.laws.pairs)
  (hj : Joins G d.frame.laws.pairs) {J : SetObj.{u}}
  (ej : J.Equiv (collapse w (value G _ o.own)))

def SameRows (W V : SetObj.{u}) :=
  ∀ j : Trace M τ.ToType, ∀ D ∈ collapse w d.rules,
    (pairSet (collapse w (address s o j)) D ∈ W ↔ pairSet (collapse w (slotAt s j)) D ∈ V)

include k hj ej

theorem to_slots (W : SetObj.{u}) (hw : W ∈ universeSet w)
    (hf : SetFunction J (collapse w d.rules) W) :
    ∃ V ∈ universeSet w, SetFunction (collapse w (indexSet s)) (collapse w d.rules) V ∧
      d.SameRows s o w W V := by
  have e := d.frame.ext
  obtain ⟨g,eg⟩ := PSet.mem_def.mp hw
  change World G at g
  change W.Equiv (collapse w g) at eg
  have mg : FunctionOn d.frame.laws.pairs (value G _ o.own) d.rules g := by
    apply (collapse_function w e k _ _ _).mp
    simpa only [SetFunction,PSet.Mem.congr_right ej,PSet.Mem.congr_right eg] using hf
  obtain ⟨f,h,ha,_⟩ := index_graph d.frame s o
  obtain ⟨t,ht,hm⟩ := Joins.rekey (l := d.frame.laws) hj false (f := f)
    (a := indexSet s) h.2 mg
  refine ⟨_,inUniverse w t,(collapse_function w e k _ _ _).mpr ht,fun j D hD => ?_⟩
  obtain ⟨v,_,ev⟩ := (collapse_mem w _ _).mp hD
  exact (pair_transport w e k (PSet.Equiv.refl _) ev eg).trans
    ((hm _ (address s o j) ((slots_exact s _).mpr ⟨j,rfl⟩) (ha j) v).symm.trans
      (pair_transport w e k (PSet.Equiv.refl _) ev (PSet.Equiv.refl _)).symm)

theorem from_slots (V : SetObj.{u}) (hv : V ∈ universeSet w)
    (hf : SetFunction (collapse w (indexSet s)) (collapse w d.rules) V) :
    ∃ W ∈ universeSet w, SetFunction J (collapse w d.rules) W ∧
      d.SameRows s o w W V := by
  have e := d.frame.ext
  obtain ⟨g,eg⟩ := PSet.mem_def.mp hv
  change World G at g
  change V.Equiv (collapse w g) at eg
  have mg : FunctionOn d.frame.laws.pairs (indexSet s) d.rules g := by
    apply (collapse_function w e k _ _ _).mp
    simpa only [SetFunction,PSet.Mem.congr_right eg] using hf
  obtain ⟨f,h,ha,hu⟩ := index_graph d.frame s o
  obtain ⟨t,ht,hm⟩ := Joins.rekey (l := d.frame.laws) hj true (f := f)
    (a := value G _ o.own) (fun x hx => by
      obtain ⟨z,hz,eq⟩ := hu x hx
      exact ⟨⟨_,(edge_parts h hz).1,hz⟩,fun a b p q => (eq _ p).trans (eq _ q).symm⟩) mg
  refine ⟨_,inUniverse w t,?_,fun j D hD => ?_⟩
  · simpa only [SetFunction,PSet.Mem.congr_right ej] using (collapse_function w e k _ _ _).mpr ht
  · obtain ⟨v,_,ev⟩ := (collapse_mem w _ _).mp hD
    exact (pair_transport w e k (PSet.Equiv.refl _) ev (PSet.Equiv.refl _)).trans
      ((hm _ (slotAt s j) (edge_parts h (ha j)).2 (ha j) v).trans
        (pair_transport w e k (PSet.Equiv.refl _) ev eg).symm)

theorem realize_ordinal (r : Roster G ℵ₀) (W : SetObj.{u}) (hw : W ∈ universeSet w)
    (hf : SetFunction J (collapse w d.rules) W) :
    ∃ L : Name B, Own M L ∧ Reads G (slots τ) L ∧
      (∀ i : τ.ToType, Has M i → Decoder G I κ (Raw.read L (key i))) ∧
      ∀ j : Trace M τ.ToType, ∀ t : I → Trace M (Color κ),
        ∃ D ∈ collapse w d.rules, ∃ y ∈ collapse w d.reals,
          pairSet (collapse w (address s o j)) D ∈ W ∧
          pairSet (collapse w (d.inputPoint t)) y ∈ D ∧
          evaluate G (Raw.read L (key j.val)) t = bitSet w r y := by
  obtain ⟨V,hv,mv,eq⟩ := d.to_slots s o w k hj ej W hw hf
  obtain ⟨L,hL,_,_,hr,hd,h⟩ := d.realize s w r k V hv mv
  refine ⟨_,hL,hr,hd,fun j t => ?_⟩
  obtain ⟨D,hD,y,hy,p,q⟩ := h j t
  exact ⟨_,hD,_,hy,(eq _ _ hD).mpr p,q⟩

end Domains

end IU1794.Extension.Internal
end
