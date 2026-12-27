import EnergyFormula1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Total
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

open IU179.Packing
variable {p : S.{u}} {q : ℝ} (D₁ : Coordinates R₁ ops U)

theorem readTerm (hv : v ∈ U) (hq : 2 < q) (eq : L.val p = q/2)
    (r : Term R₁ ops v p g i t) :
    ∃ d ∈ V, pairSet i d ∈ g ∧ Apart V O g i d ∧ ∃ l : Finset (Site W),
      Fourth.Holds d l ∧ l.Nonempty ∧ allowed R₁ l ∧ L.val t = singleTerm R₁ q (D₁.val v) l := by
  obtain ⟨d,hd,u,s,⟨x,hx,_⟩,a,n,hn,b,w⟩ := r
  obtain ⟨l,h⟩ := counted R₁ w.choose_spec.2.1 s
  obtain ⟨j,k,_⟩ := h.1 _ hx
  exact ⟨_,hd,u,a,_,h,⟨j,k⟩,⟨_,hn,_,hd,b,h.2⟩,readPower D₁ hv hn b h hq eq w⟩

theorem energyRead (hv : v ∈ U) (hq : 2 < q) (eq : L.val p = q/2)
    (h : Price R₁ ops v p t) :
    L.val t ≤ Linear.length R₁ q (D₁.val v) ^ q := by
  classical
  obtain ⟨n,hn,g,_,f,_,fn,h,r⟩ := h
  obtain ⟨k,e⟩ := N.enum _ hn
  have hi (i : Fin k) : N.tick i.val ∈ n := (ticks R₁.down e).mpr ⟨i,.refl _⟩
  choose y hy u using fun i => (fn.2 _ (hi i)).1
  choose d hd edge pair l mem used ok val using fun i =>
    readTerm D₁ hv hq eq (h _ (hi i) _ (hy i) (u i))
  have apart (i j) (ne : i ≠ j) : Disjoint (l i) (l j) :=
    Finset.disjoint_left.mpr fun x hx hz =>
      pair i _ (N.mem _) (fun b => ne (Fin.ext (tickEq b.symm))) _ (hd j) (edge j)
        _ ((mem i).2 _ hx) ((mem j).2 _ hz)
  have inj : Function.Injective l := by
    intro i j z
    by_contra ne
    obtain ⟨x,hx⟩ := used i
    exact Finset.disjoint_left.mp (apart i j ne) hx (z ▸ hx)
  have adm : Admissible (allowed R₁) (Finset.univ.image l) := by
    constructor
    · intro a ha
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
      exact ok i
    intro a ha b hb ne
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
    exact apart i j (fun w => ne (congrArg l w))
  refine le_trans (le_of_eq ?_) (IU179.Packing.energy_le _ _ _ q hq _ adm)
  rw [energy,Finset.sum_image inj.injOn]
  exact readSum (v₀ := fun i => singleTerm R₁ q (D₁.val v) (l i)) e
    ⟨fn,fun i => ⟨_,hy i,u i,val i⟩⟩ r

end IU1795.Ordinary.Total
end
