import CollapsedArrays1794

/-! Cardinal comparisons and internal bijections in the same transitive
set in which decoder arrays are quantified. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632
universe u
variable {B I : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}}
  {κ θ : Cardinal.{u}} {G : Generic M B}

def SetAtMost (U a b : SetObj.{u}) : Prop :=
  ∃ f ∈ U, (∀ x ∈ b, ∀ y ∈ a, ∀ z ∈ a, pairSet x y ∈ f → pairSet x z ∈ f → PSet.Equiv y z) ∧
    ∀ y ∈ a, ∃ x ∈ b, pairSet x y ∈ f

def SetBijection (U a b : SetObj.{u}) : Prop :=
  ∃ f ∈ U, SetFunction a b f ∧ (∀ y ∈ b, ∃ x ∈ a, pairSet x y ∈ f) ∧
    ∀ y ∈ b, ∀ x ∈ a, ∀ z ∈ a, pairSet x y ∈ f → pairSet z y ∈ f → PSet.Equiv x z

def SetInitial (U a : SetObj.{u}) := ∀ j ∈ a, ¬SetAtMost U a j

variable {c : PairClosed M B} (w : WellFounded (@Belongs B _ M G))
  (e : Extensional G) (k : Kuratowski G c)

theorem inUniverse (x : World G) : collapse w x ∈ universeSet w :=
  PSet.mem_def.mpr ⟨x,PSet.Equiv.refl _⟩

include e k

theorem setAtMost_iff (a b : World G) :
    SetAtMost (universeSet w) (collapse w a) (collapse w b) ↔ AtMost c a b := by
  constructor
  · rintro ⟨f,hf,h,h'⟩
    obtain ⟨F,ef⟩ := PSet.mem_def.mp hf
    change World G at F
    change f.Equiv (collapse w F) at ef
    refine ⟨F,fun x hx y hy z hz h₁ => ?_,fun y hy => ?_⟩
    · exact (collapse_eq w e _ _).mp (h _ ((collapse_belongs w e _ _).mpr hx)
        _ ((collapse_belongs w e _ _).mpr hy) _ ((collapse_belongs w e _ _).mpr hz)
        ((PSet.Mem.congr_right ef).mpr ((collapse_edge w e k _ _ _).mpr h₁.1))
        ((PSet.Mem.congr_right ef).mpr ((collapse_edge w e k _ _ _).mpr h₁.2)))
    · obtain ⟨x,hx,he⟩ := h' _ ((collapse_belongs w e _ _).mpr hy)
      obtain ⟨u,hu,eu⟩ := (collapse_mem w _ _).mp hx
      exact ⟨u,hu,(pair_transport w e k eu (PSet.Equiv.refl _) ef).mp he⟩
  · rintro ⟨F,h,h'⟩
    refine ⟨_,inUniverse w F,fun x hx y hy z hz h₁ h₂ => ?_,fun y hy => ?_⟩
    · obtain ⟨u,hu,eu⟩ := (collapse_mem w _ _).mp hx
      obtain ⟨v,hv,ev⟩ := (collapse_mem w _ _).mp hy
      obtain ⟨t,ht,et⟩ := (collapse_mem w _ _).mp hz
      have eq := h u hu v hv t ht ⟨(pair_transport w e k eu ev (PSet.Equiv.refl _)).mp h₁,
        (pair_transport w e k eu et (PSet.Equiv.refl _)).mp h₂⟩
      exact ev.trans (eq.symm ▸ et.symm)
    · obtain ⟨v,hv,ev⟩ := (collapse_mem w _ _).mp hy
      obtain ⟨u,hu,he⟩ := h' _ hv
      exact ⟨_,(collapse_belongs w e _ _).mpr hu,
        (pair_transport w e k (PSet.Equiv.refl _) ev (PSet.Equiv.refl _)).mpr he⟩

theorem set_initial (a : World G) (h : InitialIn c a) :
    SetInitial (universeSet w) (collapse w a) := by
  intro z hz he
  obtain ⟨x,hx,ex⟩ := (collapse_mem w _ _).mp hz
  apply h x hx
  apply (setAtMost_iff w e k _ _).mp
  unfold SetAtMost at *
  simpa only [PSet.Mem.congr_right ex] using he

theorem set_bijection (a b : World G) (h : Equinumerous c a b) :
    SetBijection (universeSet w) (collapse w a) (collapse w b) := by
  obtain ⟨f,hf,hu⟩ := h
  refine ⟨_,inUniverse w f,(collapse_function w e k _ _ _).mpr hf,fun y hy => ?_,
    fun y hy x hx z hz h₁ h₂ => ?_⟩
  · obtain ⟨v,hv,ev⟩ := (collapse_mem w _ _).mp hy
    obtain ⟨u,he,_⟩ := hu _ hv
    exact ⟨_,(collapse_belongs w e _ _).mpr (edge_parts hf he).1,
      (pair_transport w e k (PSet.Equiv.refl _) ev (PSet.Equiv.refl _)).mpr he⟩
  · obtain ⟨v,hv,ev⟩ := (collapse_mem w _ _).mp hy
    obtain ⟨u,_,eu⟩ := (collapse_mem w _ _).mp hx
    obtain ⟨t,_,et⟩ := (collapse_mem w _ _).mp hz
    have eq := (hu _ hv).unique
      ((pair_transport w e k eu ev (PSet.Equiv.refl _)).mp h₁)
      ((pair_transport w e k et ev (PSet.Equiv.refl _)).mp h₂)
    exact eu.trans (eq.symm ▸ et.symm)

theorem of_set_bijection (l : Laws G) (a b : World G)
    (h : SetBijection (universeSet w) (collapse w a) (collapse w b)) :
    Equinumerous c a b := by
  obtain ⟨f,hf,hg,hcov,hu⟩ := h
  obtain ⟨_,_,r,_,_,hr,_⟩ := l.full a b
  obtain ⟨F,hF,ef⟩ := (collapse_mem w _ _).mp ((collapse_space w e k hr _ hf).mpr hg)
  have ff : FunctionOn c a b F := (hr F).mp hF
  refine ⟨F,ff,fun y hy => ?_⟩
  obtain ⟨x,hx,he⟩ := hcov _ ((collapse_belongs w e _ _).mpr hy)
  obtain ⟨u,hu',eu⟩ := (collapse_mem w _ _).mp hx
  refine ⟨u,(pair_transport w e k eu (PSet.Equiv.refl _) ef).mp he,fun z hz => ?_⟩
  have eq := hu _ ((collapse_belongs w e _ _).mpr hy)
    _ ((collapse_belongs w e _ _).mpr (edge_parts ff hz).1) x hx
    ((PSet.Mem.congr_right ef).mpr ((collapse_edge w e k _ _ _).mpr hz)) he
  exact (collapse_eq w e _ _).mp (eq.trans eu)

end IU1794.Extension.Internal
end
