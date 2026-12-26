import RealizedArrays1794

/-! A formula on ordinary transitive sets. The quantified table and
label graphs are precisely the internal ones on the fixed domains. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632
universe u
variable {B I : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}}
  {κ θ : Cardinal.{u}} {G : Generic M B}

variable {c : PairClosed M B} (w : WellFounded (@Belongs B _ M G))
  (he : Extensional G) (hk : Kuratowski G c)

include he hk in
theorem pair_transport {a b f : World G} {x y z : SetObj.{u}}
    (hx : x.Equiv (collapse w a)) (hy : y.Equiv (collapse w b)) (hz : z.Equiv (collapse w f)) :
    pairSet x y ∈ z ↔ Edge c f a b :=
  (PSet.Mem.congr_right hz).trans ((PSet.Mem.congr_left (pairSet_congr hx hy)).trans
    (collapse_edge w he hk _ _ _))

variable [Nontrivial I] {X : I → Type u} {τ : Ordinal.{u}}
namespace Domains
variable (d : Domains G κ X) (s : Indexing G I κ τ)

def RunsIn (W A F : SetObj.{u}) (j : Trace M τ.ToType) :=
  ∃ D ∈ collapse w d.rules, pairSet (collapse w (slotAt s j)) D ∈ W ∧
    ∀ x : Trace M (Tuple X), ∃ t ∈ collapse w d.args, ∃ y ∈ collapse w d.reals,
      pairSet (collapse w (d.siteAt x)) y ∈ A ∧
      (∀ i : I, ∃ v ∈ collapse w d.alphabet,
        pairSet (collapse w (d.faceAt x i)) v ∈ F ∧
          pairSet (collapse w (d.argAt i)) v ∈ t) ∧ pairSet t y ∈ D

def CoversIn (W : SetObj.{u}) :=
  ∀ A ∈ collapse w d.outputs, ∃ j : Trace M τ.ToType,
    ∃ F ∈ collapse w d.assignments, d.RunsIn w s W A F j

def UniversalIn :=
  ∃ W ∈ universeSet w, SetFunction (collapse w (indexSet s)) (collapse w d.rules) W ∧
    d.CoversIn w s W

variable (k : Kuratowski G d.frame.laws.pairs)
include k

theorem runs_iff {L A F : World G} {l a f : SetObj.{u}}
    (hL : Belongs L (d.lists s)) (hA : Belongs A d.outputs) (hF : Belongs F d.assignments)
    (el : l.Equiv (collapse w L)) (ea : a.Equiv (collapse w A))
    (ef : f.Equiv (collapse w F)) (j : Trace M τ.ToType) :
    d.RunsIn w s l a f j ↔ d.Executes s L A F j := by
  have e := d.frame.ext
  constructor
  · rintro ⟨D,hD,h₁,h⟩
    obtain ⟨v,_,ev⟩ := (collapse_mem w _ _).mp hD
    refine ⟨v,(pair_transport w e k (PSet.Equiv.refl _) ev el).mp h₁,fun x => ?_⟩
    obtain ⟨t,ht,y,hy,h₂,h₃,h₄⟩ := h x
    obtain ⟨u,hu,eu⟩ := (collapse_mem w _ _).mp ht
    obtain ⟨b,_,eb⟩ := (collapse_mem w _ _).mp hy
    refine ⟨u,b,hu,(pair_transport w e k (PSet.Equiv.refl _) eb ea).mp h₂,
      fun i => ?_,(pair_transport w e k eu eb ev).mp h₄⟩
    obtain ⟨z,hz,h₅,h₆⟩ := h₃ i
    obtain ⟨r,_,er⟩ := (collapse_mem w _ _).mp hz
    exact ⟨r,(pair_transport w e k (PSet.Equiv.refl _) er ef).mp h₅,
      (pair_transport w e k (PSet.Equiv.refl _) er eu).mp h₆⟩
  · rintro ⟨D,hD,h⟩
    have h₁ := (edge_parts ((d.lists_spec s _).mp hL) hD).2
    obtain ⟨_,_,sa,sf,_,_⟩ := d.spaces s
    refine ⟨collapse w D,(collapse_belongs w e _ _).mpr h₁,
      (PSet.Mem.congr_right el).mpr ((collapse_edge w e k _ _ _).mpr hD),fun x => ?_⟩
    obtain ⟨t,y,ht,hy,h₂,h₃⟩ := h x
    have h₄ := (edge_parts ((sa _).mp hA) hy).2
    refine ⟨collapse w t,(collapse_belongs w e _ _).mpr ht,collapse w y,
      (collapse_belongs w e _ _).mpr h₄,(PSet.Mem.congr_right ea).mpr
        ((collapse_edge w e k _ _ _).mpr hy),fun i => ?_,(collapse_edge w e k _ _ _).mpr h₃⟩
    obtain ⟨v,hv,h₅⟩ := h₂ i
    exact ⟨collapse w v,(collapse_belongs w e _ _).mpr (edge_parts ((sf _).mp hF) hv).2,
      (PSet.Mem.congr_right ef).mpr ((collapse_edge w e k _ _ _).mpr hv),
      (collapse_edge w e k _ _ _).mpr h₅⟩

theorem covers_iff {L : World G} {l : SetObj.{u}} (hL : Belongs L (d.lists s))
    (el : l.Equiv (collapse w L)) : d.CoversIn w s l ↔ d.CoversWorld s L := by
  have e := d.frame.ext
  constructor
  · intro h A hA
    obtain ⟨j,f,hf,he'⟩ := h _ ((collapse_belongs w e _ _).mpr hA)
    obtain ⟨F,hF,ef⟩ := (collapse_mem w _ _).mp hf
    exact ⟨j,F,hF,(d.runs_iff w s k hL hA hF el (PSet.Equiv.refl _) ef j).mp he'⟩
  · intro h a ha
    obtain ⟨A,hA,ea⟩ := (collapse_mem w _ _).mp ha
    obtain ⟨j,F,hF,he'⟩ := h A hA
    exact ⟨j,collapse w F,(collapse_belongs w e _ _).mpr hF,
      (d.runs_iff w s k hL hA hF el ea (PSet.Equiv.refl _) j).mpr he'⟩

theorem universal_iff : d.UniversalIn w s ↔ d.WorldUniversal s := by
  have e := d.frame.ext
  constructor
  · rintro ⟨l,hl,hg,h⟩
    obtain ⟨L,hL,el⟩ := (collapse_mem w _ _).mp
      ((collapse_space w e k (d.lists_spec s) _ hl).mpr hg)
    exact ⟨_,hL,(d.covers_iff w s k hL el).mp h⟩
  · rintro ⟨L,hL,h⟩
    have hu : collapse w L ∈ universeSet w := PSet.mem_def.mpr ⟨L,PSet.Equiv.refl _⟩
    exact ⟨_,hu,(collapse_function w e k _ _ _).mpr ((d.lists_spec s _).mp hL),
      (d.covers_iff w s k hL (PSet.Equiv.refl _)).mpr h⟩

end Domains

end IU1794.Extension.Internal
end
