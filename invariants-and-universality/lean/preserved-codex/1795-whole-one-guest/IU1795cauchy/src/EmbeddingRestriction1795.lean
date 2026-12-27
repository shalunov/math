import DenseEmbedding1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Cauchy
open IU1795.Ordinary.Fourth
open IU1795.Ordinary.Transport
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary.Normalize IU1795.Ordinary.Weight IU1795.Ordinary.Canonical
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K Θ J Y Rl : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}
  {H : Hosts V} {C : Coding V O K Rl} {N : Clock O}
variable {W U₀ P₀ A₀ D₀ E₀ I₀ s d a b f v w r t n i g j h bank : S.{u}}
open InvariantsUniversality.Omission
open scoped BigOperators

variable {U P A₁ I δ Z e o Q X : S.{u}} {α : Type (u+2)} [NormedAddCommGroup α]
open Filter Topology

variable {d₁ d₂ d₃ : Weight.Raw.{u}}

theorem compose (c : Frame V m) (u : d₁.Sound V) (v : d₂.Sound V) (w : d₃.Sound V)
    (r : Images.TopEmbedding V d₁ d₂ f) (s : Images.TopEmbedding V d₂ d₃ g) :
    ∃ h, Images.TopEmbedding V d₁ d₃ h := by
  obtain ⟨h,hh,fn,t⟩ := chain c u.carrier v.carrier w.carrier r.inside r.inj.1 s.inside s.inj.1
  have split {x z} (e : pairSet x z ∈ h) :
      ∃ y ∈ d₂.X, pairSet x y ∈ f ∧ pairSet y z ∈ g := by
    obtain ⟨y,hy,a⟩ := (r.inj.1.2 _ (typed fn e).1).1
    obtain ⟨i,_,b⟩ := (s.inj.1.2 _ hy).1
    exact ⟨_,hy,a,(PSet.Mem.congr_left (pairSet_congr (.refl _)
      (unique fn e (t _ _ _ a b)))).mpr b⟩
  refine ⟨h,⟨hh,⟨fn,?_⟩,?_⟩,?_,?_⟩
  · intro i hi a ha b hb l k
    obtain ⟨x,hx,x₁,x₂⟩ := split l
    obtain ⟨y,hy,y₁,y₂⟩ := split k
    have e := s.inj.2 _ hi _ hx _ hy x₂ y₂
    exact r.inj.2 _ hx _ ha _ hb x₁ (by
      exact (PSet.Mem.congr_left (pairSet_congr (.refl _) e)).mpr y₁)
  · intro a b d x y z p l k m₀
    obtain ⟨_,_,x₁,x₂⟩ := split l
    obtain ⟨_,_,y₁,y₂⟩ := split k
    obtain ⟨_,_,z₁,z₂⟩ := split m₀
    exact s.map (r.map p x₁ y₁ z₁) x₂ y₂ z₂
  · intro d hd
    obtain ⟨b,hb,l⟩ := s.continuous d hd
    obtain ⟨a,ha,k⟩ := r.continuous b hb
    refine ⟨_,ha,fun x hx z e => ?_⟩
    obtain ⟨y,hy,x₁,x₂⟩ := split e
    exact (k _ hx _ x₁).trans (l _ hy _ x₂)
  intro a ha
  obtain ⟨b,hb,k⟩ := r.inverse a ha
  obtain ⟨d,hd,l⟩ := s.inverse b hb
  refine ⟨_,hd,fun x hx z e => ?_⟩
  obtain ⟨y,hy,x₁,x₂⟩ := split e
  exact (k _ hx _ x₁).trans (l _ hy _ x₂)

theorem omission (c : Frame V m) (u : d₁.Sound V) (v : d₂.Sound V)
    (r : Images.TopEmbedding V d₁ d₂ f) (h : Omitted V N t d₁) : Omitted V N t d₂ := by
  intro a ha d e s alt E w
  obtain ⟨F,k⟩ := compose c u v s r w
  exact h a ha d e s alt F k

end IU1795.Ordinary.Cauchy
end
