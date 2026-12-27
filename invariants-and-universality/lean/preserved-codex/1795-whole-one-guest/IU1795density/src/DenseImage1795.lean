import RationalDensity1795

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

def SmallDensity (V X o Θ : S.{u}) :=
  ∃ d ∈ V, Normalize.sub d X ∧ SetAtMost V d Θ ∧
    ∀ a ∈ o, ∀ x ∈ a, ∃ y ∈ a, y ∈ d

theorem denseImage {guest : Weight.Raw.{u}} {Cat : Catalog.{u}}
    (metric : Images.MetricGuest V N guest D₀ Y)
    (reg : Register M V θ Cat R₀) (c : Frame V m) (ho : O ∈ V)
    (ht : segment M θ ∈ V) (hu : U ∈ V) (hf : f ∈ V) (fn : SetFunction U guest.X f)
    (dense : DenseGraph U guest.X f N D₀ Y)
    (codes : ∀ a ∈ U, ∀ k ∈ O, Cat.rep M (pairSet a k)) :
    SmallDensity V guest.X guest.opens (segment M θ) := by
  obtain ⟨d,hd,mem⟩ := separate c metric.sound.carrier (fun x => ∃ v ∈ U, pairSet v x ∈ f)
    ((con c hu).some ((con c hf).edge (var c) (var c).wk))
  have sub : Normalize.sub d guest.X := fun _ h => ((mem _).mp h).1
  let r := fun (i x : S.{u}) => ∃ v ∈ U, pairSet (pairSet v (N.tick 0)) i ∈ R₀ ∧ pairSet v x ∈ f
  have rel : Relation c r := fun i x => (con c hu).some
    (((con c reg.inside).edge ((var c).pair (con c (c.down ho (N.mem 0)))) i.wk).and
      ((con c hf).edge (var c) x.wk))
  obtain ⟨F,hF,_,read⟩ := rel.collect ht hd
  refine ⟨_,hd,sub,⟨_,hF,?_,?_⟩,?_⟩
  · intro i hi a ha b hb u v
    obtain ⟨x,_,l,t⟩ := (read _ hi _ ha).mp u
    obtain ⟨y,_,l',t'⟩ := (read _ hi _ hb).mp v
    exact unique fn t ((shift (groundPair_inj (reg.unique _ _ _ l l')).1).mpr t')
  · intro a ha
    obtain ⟨x,hx,u⟩ := ((mem _).mp ha).2
    obtain ⟨i,hi,v⟩ := reg.total _ (codes _ hx _ (N.mem 0))
    exact ⟨_,hi,(read _ hi _ ha).mpr ⟨_,hx,v,u⟩⟩
  intro a ha x hx
  obtain ⟨n,k,pos,h⟩ := metric.metric.localBase _ ha _ hx
  obtain ⟨v,hv,y,hy,u,t⟩ := dense _ (metric.sound.subsets _ ha _ hx) n k pos
  exact ⟨_,h _ hy t,(mem _).mpr ⟨hy,_,hv,u⟩⟩

end IU1795.Ordinary.Density
end
