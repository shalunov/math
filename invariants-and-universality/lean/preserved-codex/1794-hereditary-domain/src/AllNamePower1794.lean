import NameRestriction1794

/-! All internal subsets arise from actual subnames of the ground spread.
This also works for subsets appearing for the first time in the extension. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}
variable {P B : Type (u+1)} [PartialOrder P] [CompleteBooleanAlgebra B]
  {e : Presentation P B} {k : P → Obj.{u}}
variable {D T S : Obj.{u}}

theorem Possible.condition {p q : Obj.{u}} (eq : p.Equiv q)
    (h : Possible T C R S x y p) : Possible T C R S x y q := by
  obtain ⟨b,hb,w,hw,he,hl,hr⟩ := h
  exact ⟨_,hb,_,hw,he,(PSet.Mem.congr_left (pairSet_congr eq (.refl _))).mp hl,
    hr.move (.refl _) (.refl _) eq⟩

namespace Context
variable (l : Context V C R g e k)
include l

theorem nice (ha : a ∈ V) (na : IsName C a) (hd : D ∈ V) (sp : Spread C R a D)
    (hz : z ∈ byNames V C g) (sub : z ⊆ evalAt C g a) :
    ∃ b ∈ V, b ⊆ D ∧ z.Equiv (evalAt C g b) := by
  obtain ⟨y,hy,ny,ey⟩ := in_extension.mp hz
  obtain ⟨T,S,L,h₁,h₂⟩ := l.bound ha hy
  have ht := L.t
  have hs := L.s
  have hc := l.c
  have hr := l.r
  obtain ⟨b,hb,hsub,h⟩ := l.keep na hd sp L.tr h₁ (fun x => x ∈ evalAt C g y)
    (fun x => Possible T C R S x y) (by unfold Possible Rel tag3; ground_formula)
    (fun _ _ _ => Possible.condition) (fun _ hx nx => L.member hx nx h₂ ny)
    (fun _ _ eq => (PSet.Mem.congr_left eq).mp)
  refine ⟨b,hb,hsub,PSet.Mem.ext fun w => ?_⟩
  rw [h,← PSet.Mem.congr_right ey]
  exact ⟨fun hw => ⟨PSet.subset_iff.mp sub hw,hw⟩,And.right⟩

theorem constant_family (ha : a ∈ V) (h : ∀ x ∈ a, IsName C x) :
    ∃ b ∈ V, IsName C b ∧ ∀ z, z ∈ evalAt C g b ↔ ∃ x ∈ a, z.Equiv (evalAt C g x) := by
  obtain ⟨b,hb,hp⟩ := l.d.product ha l.c
  refine ⟨b,hb,intro_name ?_,fun z => ?_⟩
  · intro z hz
    obtain ⟨x,hx,w,hw,ez⟩ := (hp _).mp hz
    exact ⟨_,h _ hx,_,hw,ez⟩
  · rw [eval_edge]
    constructor
    · rintro ⟨x,p,_,_,he,ez⟩
      obtain ⟨t,ht,_,_,et⟩ := (hp _).mp he
      exact ⟨_,ht,ez.trans (eval_congr _ _ (groundPair_inj et).1)⟩
    · rintro ⟨x,hx,ez⟩
      obtain ⟨p,hg⟩ := l.gen.2.1
      have hc := PSet.subset_iff.mp l.gen.1 hg
      exact ⟨x,p,hc,hg,(hp _).mpr ⟨_,hx,_,hc,.refl _⟩,ez⟩

theorem power_name (ha : a ∈ V) (na : IsName C a) :
    ∃ b ∈ V, IsName C b ∧ FullSubsets (byNames V C g) (evalAt C g a) (evalAt C g b) := by
  obtain ⟨D,hd,sp⟩ := l.spread ha
  obtain ⟨L,hl,ps⟩ := l.d.power hd
  obtain ⟨b,hb,nb,h⟩ := l.constant_family hl (fun y hy =>
    sub_name sp na ((ps y (l.d.trans hl hy)).mp hy))
  refine ⟨b,hb,nb,fun z hz => (h z).trans ?_⟩
  constructor
  · rintro ⟨x,hx,ex⟩
    apply PSet.subset_iff.mpr
    intro y hy
    exact PSet.subset_iff.mp (l.sub_value sp ((ps x (l.d.trans hl hx)).mp hx))
      ((PSet.Mem.congr_right ex).mp hy)
  · intro sub
    obtain ⟨x,hx,he,ex⟩ := l.nice ha na hd sp hz sub
    exact ⟨_,(ps _ hx).mpr he,ex⟩

theorem powers (ha : a ∈ byNames V C g) :
    ∃ p ∈ byNames V C g, FullSubsets (byNames V C g) a p := by
  obtain ⟨x,hx,nx,ex⟩ := in_extension.mp ha
  obtain ⟨p,hp,np,h⟩ := l.power_name hx nx
  refine ⟨_,in_extension.mpr ⟨_,hp,np,.refl _⟩,?_⟩
  simpa only [FullSubsets,PSet.subset_iff,PSet.Mem.congr_right ex] using h

end Context
end IU1794.Extension.Internal.Ordinary.Total
end
