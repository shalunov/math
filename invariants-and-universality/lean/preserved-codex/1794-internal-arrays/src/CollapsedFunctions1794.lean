import InternalCollapse1794

/-! Internal powers and function spaces after the transitive collapse.
Quantifiers over candidate subsets and graphs stay in the collapsed
universe. Function evaluation uses literal Kuratowski pairs. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632
universe u
variable {B I : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}}
  {κ θ : Cardinal.{u}} {G : Generic M B}


abbrev SetObj := PSet.{u+1}

def pairSet (x y : SetObj.{u}) : SetObj.{u} := {{x},{x,y}}

theorem pairSet_congr {x y x' y' : SetObj.{u}} (e : x.Equiv x') (f : y.Equiv y') :
    (pairSet x y).Equiv (pairSet x' y') := by
  have h : PSet.Equiv ({x} : PSet) ({x'} : PSet) := by
    apply PSet.Mem.ext
    intro z
    rw [PSet.mem_singleton,PSet.mem_singleton]
    exact ⟨fun k => k.trans e,fun k => k.trans e.symm⟩
  have k : PSet.Equiv ({x,y} : PSet) ({x',y'} : PSet) := by
    apply PSet.Mem.ext
    intro z
    rw [PSet.mem_pair,PSet.mem_pair]
    exact or_congr ⟨fun p => p.trans e,fun p => p.trans e.symm⟩
      ⟨fun p => p.trans f,fun p => p.trans f.symm⟩
  apply PSet.Mem.ext
  intro z
  rw [pairSet,pairSet,PSet.mem_pair,PSet.mem_pair]
  exact or_congr ⟨fun p => p.trans h,fun p => p.trans h.symm⟩
    ⟨fun p => p.trans k,fun p => p.trans k.symm⟩

def SetFunction (a b f : SetObj.{u}) : Prop :=
  (∀ z ∈ f, ∃ x ∈ a, ∃ y ∈ b, PSet.Equiv z (pairSet x y)) ∧
  ∀ x ∈ a, (∃ y ∈ b, pairSet x y ∈ f) ∧
    ∀ y ∈ b, ∀ z ∈ b, pairSet x y ∈ f → pairSet x z ∈ f → PSet.Equiv y z

variable {c : PairClosed M B} (w : WellFounded (@Belongs B _ M G))
  (he : Extensional G) (hk : Kuratowski G c)
include he

theorem collapse_power {a p : World G} (h : PowerOf a p) (x : SetObj.{u})
    (hx : x ∈ universeSet w) : x ∈ collapse w p ↔ x ⊆ collapse w a := by
  obtain ⟨z,ez⟩ := PSet.mem_def.mp hx
  change World G at z
  change x.Equiv (collapse w z) at ez
  rw [PSet.Mem.congr_left ez,collapse_belongs w he,h,PSet.subset_iff]
  constructor
  · intro hs y hy
    obtain ⟨v,hv,e⟩ := (collapse_mem w _ z).mp ((PSet.Mem.congr_right ez).mp hy)
    exact (PSet.Mem.congr_left e).mpr ((collapse_belongs w he _ _).mpr (hs v hv))
  · intro hs y hy
    exact (collapse_belongs w he _ _).mp (hs ((PSet.Mem.congr_right ez).mpr
      ((collapse_belongs w he _ _).mpr hy)))

include hk

theorem collapse_edge (f x y : World G) :
    pairSet (collapse w x) (collapse w y) ∈ collapse w f ↔ Edge c f x y :=
  (PSet.Mem.congr_left (collapse_pair w hk x y)).symm.trans (collapse_belongs w he _ _)

theorem collapse_function (a b f : World G) :
    SetFunction (collapse w a) (collapse w b) (collapse w f) ↔ FunctionOn c a b f := by
  constructor
  · rintro ⟨hs,ht⟩
    refine ⟨fun z hz => ?_,fun x hx => ?_⟩
    · obtain ⟨x,hx,y,hy,e⟩ := hs _ ((collapse_belongs w he _ _).mpr hz)
      obtain ⟨u,hu,eu⟩ := (collapse_mem w _ _).mp hx
      obtain ⟨v,hv,ev⟩ := (collapse_mem w _ _).mp hy
      exact ⟨u,v,hu,hv,(collapse_eq w he _ _).mp
        ((e.trans (pairSet_congr eu ev)).trans (collapse_pair w hk _ _).symm)⟩
    · obtain ⟨⟨y,hy,ey⟩,hu⟩ := ht _ ((collapse_belongs w he _ _).mpr hx)
      obtain ⟨v,hv,ev⟩ := (collapse_mem w _ _).mp hy
      refine ⟨⟨v,hv,(collapse_edge w he hk _ _ _).mp ((PSet.Mem.congr_left
        (pairSet_congr (PSet.Equiv.refl _) ev)).mp ey)⟩,?_⟩
      have bound (t : World G) (h : Edge c f x t) : collapse w t ∈ collapse w b := by
        obtain ⟨r,hr,s,hs',e⟩ := hs _ ((collapse_edge w he hk _ _ _).mpr h)
        obtain ⟨u,_,eu⟩ := (collapse_mem w _ _).mp hr
        obtain ⟨z,hz,ez⟩ := (collapse_mem w _ _).mp hs'
        have eq := (collapse_eq w he (ordered c x t) (ordered c u z)).mp
          ((collapse_pair w hk x t).trans ((e.trans (pairSet_congr eu ez)).trans
            (collapse_pair w hk u z).symm))
        have inj (a b d e : World G) : ordered c a b = ordered c d e → b = e := by
          induction a using Quotient.inductionOn with
          | _ a =>
            induction b using Quotient.inductionOn with
            | _ b =>
              induction d using Quotient.inductionOn with
              | _ d =>
                induction e using Quotient.inductionOn with
                | _ e => exact fun k => value_eq.mpr (pair_eq.mp (value_eq.mp k)).2
        rw [inj _ _ _ _ eq]
        exact (collapse_belongs w he _ _).mpr hz
      intro t z ht' hz
      exact (collapse_eq w he _ _).mp (hu _ (bound _ ht') _ (bound _ hz)
        ((collapse_edge w he hk _ _ _).mpr ht') ((collapse_edge w he hk _ _ _).mpr hz))
  · intro h
    refine ⟨fun z hz => ?_,fun x hx => ?_⟩
    · obtain ⟨v,hv,e⟩ := (collapse_mem w _ _).mp hz
      obtain ⟨x,y,hx,hy,rfl⟩ := h.1 v hv
      exact ⟨_,(collapse_belongs w he _ _).mpr hx,_,(collapse_belongs w he _ _).mpr hy,
        e.trans (collapse_pair w hk _ _)⟩
    · obtain ⟨u,hu,eu⟩ := (collapse_mem w _ _).mp hx
      obtain ⟨⟨v,hv,ev⟩,unique⟩ := h.2 u hu
      refine ⟨⟨_,(collapse_belongs w he _ _).mpr hv,
        (PSet.Mem.congr_left (pairSet_congr eu (PSet.Equiv.refl _))).mpr
          ((collapse_edge w he hk _ _ _).mpr ev)⟩,?_⟩
      intro y hy z hz hy' hz'
      obtain ⟨r,_,er⟩ := (collapse_mem w _ _).mp hy
      obtain ⟨s,_,es⟩ := (collapse_mem w _ _).mp hz
      have e := unique r s ((collapse_edge w he hk _ _ _).mp
        ((PSet.Mem.congr_left (pairSet_congr eu er)).mp hy'))
        ((collapse_edge w he hk _ _ _).mp ((PSet.Mem.congr_left (pairSet_congr eu es)).mp hz'))
      exact er.trans (e.symm ▸ es.symm)

theorem collapse_space {a b p : World G} (h : SpaceOf c a b p) (x : SetObj.{u})
    (hx : x ∈ universeSet w) :
    x ∈ collapse w p ↔ SetFunction (collapse w a) (collapse w b) x := by
  obtain ⟨z,ez⟩ := PSet.mem_def.mp hx
  change World G at z
  change x.Equiv (collapse w z) at ez
  rw [PSet.Mem.congr_left ez,collapse_belongs w he,h,← collapse_function w he hk]
  unfold SetFunction
  simp only [PSet.Mem.congr_right ez]

end IU1794.Extension.Internal
end
