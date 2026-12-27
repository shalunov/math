import RationalCodes1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Density
open IU1795.Ordinary.Banach
open IU1795.Ordinary.Norm
open IU1795.Ordinary.Total
open IU1795.Ordinary.Linear
open IU1795.Ordinary.Scalar
open IU1795.Ordinary.Size
open IU1795.Ordinary.Cauchy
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

variable {U P A₁ I δ Z e o Q X : S.{u}}

variable {S₀ F₀ R₀ T₀ Z₀ δ₀ : S.{u}}

variable {L : Line V N X} {ops : Operations L} {R₁ : Rules c W N}
    {x₀ y₀ z₀ : Site W →₀ ℝ}
variable {k : ℕ} {r₁ r₂ : ℝ} {D₁ : Coordinates R₁ ops U}
variable {p Γ : S.{u}}

open scoped Classical
variable {T₁ ν mapping base test : S.{u}} {l : Digit.{u} k → S.{u}}

open Filter Topology
variable {α : Type (u+2)} [NormedAddCommGroup α] [NormedSpace ℝ α]
  {C₀ Y₀ B₀ : S.{u}}

open UniformSpace

variable (D₁ : Coordinates R₁ ops U)

theorem recode (hv : v ∈ U) (rat : Rational (D₁.val v)) :
    ∃ g ∈ V, Recode ops W g v := by
  obtain ⟨hv',s,hs,sub,fin,fn,_⟩ := (D₁.all _).mp hv
  let r := fun (x i : S.{u}) => ∃ b ∈ X, pairSet x b ∈ v ∧ pairSet i b ∈ ops.rational
  have d : Relation c r := fun x i => (con c L.inside).some
    (((con c hv').edge x.wk (var c)).and ((con c ops.rationalIn).edge i.wk (var c)))
  have total : MapsTo s O r := by
    intro x hx
    obtain ⟨b,hb,h⟩ := (fn.2 _ hx).1
    have w := sub _ hx
    have val := (((D₁.read _ hv).atKey (pt w) b hb).mp ((shift (repPt w)).mpr h)).2
    obtain ⟨q,hq⟩ := rat (pt w)
    refine ⟨⟨_,ratIn N q,_,hb,h,rationalIndex ops _ hb q (val.trans hq.symm)⟩,?_⟩
    rintro i hi j hj ⟨b,_,u,g⟩ ⟨b',_,u',g'⟩
    exact indexUnique ops hi hj g ((PSet.Mem.congr_left
      (pairSet_congr (.refl j) (unique fn u u'))).mpr g')
  obtain ⟨g,hg,gn,t⟩ := d.graph hs L.omega total
  refine ⟨_,hg,⟨_,hs,sub,fin,gn⟩,fun x _ b hb => ?_⟩
  constructor
  · intro h
    have hx := (typed fn h).1
    obtain ⟨i,hi,u⟩ := (gn.2 _ hx).1
    obtain ⟨a,_,w,v⟩ := (t _ hx _ hi).mp u
    exact ⟨_,hi,u,(PSet.Mem.congr_left (pairSet_congr (.refl _) (unique fn w h))).mp v⟩
  rintro ⟨i,hi,u,z⟩
  obtain ⟨a,_,w,l⟩ := (t _ (typed gn u).1 _ hi).mp u
  exact (PSet.Mem.congr_left (pairSet_congr (.refl _) (unique ops.fn l z))).mp w

structure Depot (D₁ : Coordinates R₁ ops U) (Y f : S.{u}) : Prop where
  inside : Y ∈ V
  coded : ∀ t ∈ Y, ∃ s ∈ V, Normalize.sub s W ∧ FiniteIn V O s ∧ SetFunction s O t
  graph : f ∈ V
  fn : SetFunction Y U f
  all : ∀ v ∈ U, Rational (D₁.val v) → ∃ g ∈ Y, pairSet g v ∈ f
  read : ∀ g v, pairSet g v ∈ f → Rational (D₁.val v)

end IU1795.Ordinary.Density
end
