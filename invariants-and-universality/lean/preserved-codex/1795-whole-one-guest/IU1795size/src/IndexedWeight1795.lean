import BallBasis1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Size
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

variable {R₀ : S.{u}} {g₀ : Weight.Raw.{u}}
  (guest : Images.MetricGuest V N g₀ D₀ Y)
  {Cat : Catalog.{u}} (reg : Register M V θ Cat R₀)

include guest reg in
theorem small (c : Frame V m) (choice : InternalChoice V) (ho : O ∈ V)
    (ht : segment M θ ∈ V) (hu : U ∈ V) (hf : f ∈ V) (fn : SetFunction U g₀.X f)
    (dense : DenseGraph U g₀.X f N D₀ Y)
    (codes : ∀ a ∈ U, ∀ k ∈ O, Cat.rep M (pairSet a k)) :
    SmallWeight V g₀.opens (segment M θ) := by
  let r := AtIndex O U g₀.X D₀ Y f (N.tick 1) R₀
  have rel : Relation c r := indexD guest c ho hu hf reg.inside
  obtain ⟨base,hb,u⟩ := separate c guest.sound.topology (fun s => ∃ i ∈ segment M θ, r s i)
    ((con c ht).some (rel (var c).wk (var c)))
  have sub (s) (hs : s ∈ base) := ((u _).mp hs).1
  obtain ⟨d,hd,b,q⟩ := rel.collect hb ht
  have total (s) (hs : s ∈ base) : ∃ i ∈ segment M θ, pairSet s i ∈ d := by
    obtain ⟨i,hi,h⟩ := ((u _).mp hs).2
    exact ⟨_,hi,(q _ hs _ hi).mpr h⟩
  obtain ⟨v,hv,fn',t⟩ := choice hb ht hd b total
  refine ⟨_,hb,_,hv,⟨sub,?_⟩,fn',?_⟩
  · intro a ha x hx
    obtain ⟨s,hs,h,k,l⟩ := refineBall guest reg dense codes ha hx
    exact ⟨_,(u _).mpr ⟨hs,h⟩,k,l⟩
  intro i hi a ha z hz l w
  exact indexUnique guest reg fn (sub _ ha) (sub _ hz)
    ((q _ ha _ hi).mp (PSet.subset_iff.mp t l)) ((q _ hz _ hi).mp (PSet.subset_iff.mp t w))

end IU1795.Ordinary.Size
end
