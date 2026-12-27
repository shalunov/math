import BallIndex1795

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
variable (guest : Images.MetricGuest V N g₀ D₀ Y)
  {Cat : Catalog.{u}} (reg : Register M V θ Cat R₀)
include guest reg in
theorem indexUnique (fn : SetFunction U g₀.X f) (ha : a ∈ g₀.opens) (hb : b ∈ g₀.opens)
    (l : AtIndex O U g₀.X D₀ Y f (N.tick 1) R₀ a i)
    (r : AtIndex O U g₀.X D₀ Y f (N.tick 1) R₀ b i) : a.Equiv b := by
  obtain ⟨s,_,k,_,u,x,_,v,h⟩ := l
  obtain ⟨t,_,j,_,w,y,_,z,h'⟩ := r
  obtain ⟨st,kj⟩ := groundPair_inj (reg.unique _ _ _ u w)
  have xy := unique fn v ((shift st).mpr z)
  have eq (d) (hd : d ∈ g₀.X) : d ∈ a ↔ d ∈ b := by
    rw [h _ hd,h' _ hd]
    simp only [below,PSet.Mem.congr_left (pairSet_congr (pairSet_congr xy (.refl d))
      (.refl _)),PSet.Mem.congr_left (pairSet_congr (.refl (N.tick 1)) kj)]
  apply PSet.Mem.ext
  exact fun _ => ⟨fun h => (eq _ (guest.sound.subsets _ ha _ h)).mp h,
    fun h => (eq _ (guest.sound.subsets _ hb _ h)).mpr h⟩

include guest reg in
theorem refineBall (dense : DenseGraph U g₀.X f N D₀ Y)
    (codes : ∀ a ∈ U, ∀ k ∈ O, Cat.rep M (pairSet a k))
    (ha : a ∈ g₀.opens) (hx : b ∈ a) :
    ∃ s ∈ g₀.opens, (∃ i ∈ segment M θ, AtIndex O U g₀.X D₀ Y f (N.tick 1) R₀ s i) ∧
      b ∈ s ∧ Normalize.sub s a := by
  obtain ⟨n,k,pos,v⟩ := guest.metric.localBase _ ha _ hx
  have hb := guest.sound.subsets _ ha _ hx
  obtain ⟨u,hu,x,he,w,h⟩ := dense _ hb 1 (k+1) one_pos
  obtain ⟨s,hs,z⟩ := guest.metric.balls _ he 1 (k+1) one_pos
  obtain ⟨i,hi,e⟩ := reg.total _ (codes _ hu _ (N.mem (k+1)))
  refine ⟨_,hs,⟨_,hi,_,hu,_,N.mem (k+1),e,_,he,w,
    fun y hy => (z _).trans (and_iff_right hy)⟩,(z _).mpr ⟨hb,flip guest h⟩,?_⟩
  intro y hy
  obtain ⟨q,r⟩ := (z _).mp hy
  exact v _ q (twice guest _ _ _ _ _ pos h r)

end IU1795.Ordinary.Size
end
