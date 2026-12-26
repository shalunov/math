import OrdinalGraphs1794

/-! Family universality with actual ordinal domains in ordinary sets.
The family is an element of the internal powerset of the decoder set,
and its enumeration is a set in the same universe. -/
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

def ReadsIn (D A F : SetObj.{u}) :=
  ∀ x : Trace M (Tuple X), ∃ t ∈ collapse w d.args, ∃ y ∈ collapse w d.reals,
    pairSet (collapse w (d.siteAt x)) y ∈ A ∧
    (∀ i : I, ∃ v ∈ collapse w d.alphabet,
      pairSet (collapse w (d.faceAt x i)) v ∈ F ∧
        pairSet (collapse w (d.argAt i)) v ∈ t) ∧ pairSet t y ∈ D

def OrdinalCovers (J W : SetObj.{u}) :=
  ∀ A ∈ collapse w d.outputs, ∃ i ∈ J, ∃ D ∈ collapse w d.rules, pairSet i D ∈ W ∧
    ∃ F ∈ collapse w d.assignments, d.ReadsIn w D A F

def OrdinalUniversal (J : SetObj.{u}) :=
  ∃ W ∈ universeSet w, SetFunction J (collapse w d.rules) W ∧ d.OrdinalCovers w J W

def FamilyIn (J : SetObj.{u}) :=
  ∃ S ∈ collapse w d.catalogue, ∃ W ∈ universeSet w, SetFunction J S W ∧
    (∀ D ∈ S, ∃ i ∈ J, pairSet i D ∈ W) ∧
    ∀ A ∈ collapse w d.outputs, ∃ D ∈ S, ∃ F ∈ collapse w d.assignments, d.ReadsIn w D A F

include d ej in
theorem addresses (i : SetObj.{u}) :
    i ∈ J ↔ ∃ j, i.Equiv (collapse w (address s o j)) := by
  rw [PSet.Mem.congr_right ej,collapse_mem]
  constructor
  · rintro ⟨x,hx,ex⟩
    induction x using Quotient.inductionOn with
    | _ v =>
      obtain ⟨j,hj,e⟩ := o.segment _ v.property hx
      exact ⟨⟨j,hj⟩,ex.trans ((collapse_eq w d.frame.ext _ _).mpr (value_eq.mpr e))⟩
  · rintro ⟨j,e⟩
    exact ⟨address s o j,G.mono (checkedRoster_mem_at τ j.val).ge G.top,e⟩

include ej in
theorem rows_iff {W V : SetObj.{u}} (h : d.SameRows s o w W V) :
    d.OrdinalCovers w J W ↔ d.CoversIn w s V := by
  constructor
  · intro h₁ A hA
    obtain ⟨i,hi,D,hD,p,F,hF,h₂⟩ := h₁ A hA
    obtain ⟨j,e⟩ := (d.addresses s o w ej i).mp hi
    exact ⟨j,F,hF,D,hD,(h j D hD).mp ((PSet.Mem.congr_left
      (pairSet_congr e (PSet.Equiv.refl _))).mp p),h₂⟩
  · intro h₁ A hA
    obtain ⟨j,F,hF,D,hD,p,h₂⟩ := h₁ A hA
    exact ⟨_,(d.addresses s o w ej _).mpr ⟨j,PSet.Equiv.refl _⟩,D,hD,
      (h j D hD).mpr p,F,hF,h₂⟩

include k hj ej in
theorem ordinal_iff :
    d.OrdinalUniversal w J ↔ d.UniversalIn w s := by
  constructor
  · rintro ⟨W,hw,hf,h⟩
    obtain ⟨V,hv,mv,eq⟩ := d.to_slots s o w k hj ej W hw hf
    exact ⟨_,hv,mv,(d.rows_iff s o w ej eq).mp h⟩
  · rintro ⟨V,hv,mv,h⟩
    obtain ⟨W,hw,hf,eq⟩ := d.from_slots s o w k hj ej V hv mv
    exact ⟨_,hw,hf,(d.rows_iff s o w ej eq).mpr h⟩

include k ej in
theorem familyIn_iff (im : Images G d.frame.laws.pairs) :
    d.FamilyIn w J ↔ d.OrdinalUniversal w J := by
  have e := d.frame.ext
  constructor
  · rintro ⟨S,hS,W,hw,hwf,hs,h⟩
    have sub := PSet.subset_iff.mp ((collapse_power w e d.catalogue_spec _
      (transitive w (inUniverse w _) hS)).mp hS)
    obtain ⟨s',_,es⟩ := (collapse_mem w _ _).mp hS
    obtain ⟨f,ef⟩ := PSet.mem_def.mp hw
    change World G at f
    change W.Equiv (collapse w f) at ef
    have hf : FunctionOn d.frame.laws.pairs (value G _ o.own) s' f := by
      apply (collapse_function w e k _ _ _).mp
      simpa only [SetFunction,PSet.Mem.congr_right ej,PSet.Mem.congr_right es,
        PSet.Mem.congr_right ef] using hwf
    have hv : FunctionOn d.frame.laws.pairs (value G _ o.own) d.rules f := by
      have ss (v : World G) (h : Belongs v s') : Belongs v d.rules :=
        (collapse_belongs w e _ _).mp (sub ((PSet.Mem.congr_right es).mpr
          ((collapse_belongs w e _ _).mpr h)))
      constructor
      · intro z hz
        obtain ⟨x,y,hx,hy,eq⟩ := hf.1 z hz
        exact ⟨x,y,hx,ss y hy,eq⟩
      · intro x hx
        obtain ⟨⟨v,hv,he⟩,hu⟩ := hf.2 _ hx
        exact ⟨⟨v,ss _ hv,he⟩,hu⟩
    refine ⟨W,hw,?_,fun A hA => ?_⟩
    · simpa only [SetFunction,PSet.Mem.congr_right ej,PSet.Mem.congr_right ef] using
        (collapse_function w e k _ _ _).mpr hv
    · obtain ⟨D,hD,F,hF,h'⟩ := h A hA
      obtain ⟨i,hi,p⟩ := hs D hD
      exact ⟨_,hi,D,sub hD,p,F,hF,h'⟩
  · rintro ⟨W,hw,hwf,h⟩
    obtain ⟨f,ef⟩ := PSet.mem_def.mp hw
    change World G at f
    change W.Equiv (collapse w f) at ef
    have hf : FunctionOn d.frame.laws.pairs (value G _ o.own) d.rules f := by
      apply (collapse_function w e k _ _ _).mp
      simpa only [SetFunction,PSet.Mem.congr_right ej,PSet.Mem.congr_right ef] using hwf
    obtain ⟨S,hS⟩ := im d.rules f
    have hv : FunctionOn d.frame.laws.pairs (value G _ o.own) S f := by
      constructor
      · intro z hz
        obtain ⟨x,y,hx,hy,rfl⟩ := hf.1 z hz
        exact ⟨x,y,hx,(hS _).mpr ⟨hy,x,hz⟩,rfl⟩
      · intro x hx
        obtain ⟨⟨v,hv,he⟩,hu⟩ := hf.2 _ hx
        exact ⟨⟨v,(hS _).mpr ⟨hv,x,he⟩,he⟩,hu⟩
    refine ⟨collapse w S,(collapse_belongs w e _ _).mpr ((d.catalogue_spec S).mpr
      (fun v hv => ((hS v).mp hv).1)),W,hw,?_,fun D hD => ?_,fun A hA => ?_⟩
    · simpa only [SetFunction,PSet.Mem.congr_right ej,PSet.Mem.congr_right ef] using
        (collapse_function w e k _ _ _).mpr hv
    · obtain ⟨v,hv,ev⟩ := (collapse_mem w _ _).mp hD
      obtain ⟨_,x,he⟩ := (hS _).mp hv
      exact ⟨_,(PSet.Mem.congr_right ej).mpr ((collapse_belongs w e _ _).mpr
        (edge_parts hf he).1),(pair_transport w e k (PSet.Equiv.refl _) ev ef).mpr he⟩
    · obtain ⟨i,hi,D,hD,p,F,hF,h'⟩ := h A hA
      obtain ⟨v,hv,ev⟩ := (collapse_mem w _ _).mp hD
      obtain ⟨x,_,ex⟩ := (collapse_mem w _ _).mp ((PSet.Mem.congr_right ej).mp hi)
      exact ⟨D,(collapse_mem w _ _).mpr ⟨v,(hS _).mpr ⟨hv,x,
        (pair_transport w e k ex ev ef).mp p⟩,ev⟩,F,hF,h'⟩

end Domains

end IU1794.Extension.Internal
end
