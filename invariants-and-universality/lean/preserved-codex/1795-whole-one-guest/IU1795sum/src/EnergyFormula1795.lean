import PartEnergy1795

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

def Term (R₁ : Rules c W N) (ops : Operations L) (v p g i y : S.{u}) :=
  ∃ d ∈ V, pairSet i d ∈ g ∧ Normalize.sub d W ∧ (∃ x ∈ d, x ∈ W) ∧ Apart V O g i d ∧
    ∃ n ∈ O, R₁.good n d ∧ PowerTerm ops v n d p y

def Price (R₁ : Rules c W N) (ops : Operations L) (v p y : S.{u}) :=
  ∃ n ∈ O, ∃ g ∈ V, SumOver ops n (Term R₁ ops v p g) y

theorem termD (R₁ : Rules c W N) (ops : Operations L) {a b : A → S.{u}}
    (hv : T c R x) (hp : T c R y) (hg : T c R z) (hi : T c R a) (hy : T c R b) :
    D c R (fun u => Term R₁ ops (x u) (y u) (z u) (a u) (b u)) :=
  ((hg.wk.edge hi.wk (var c)).and ((subD (var c) (con c R₁.inside)).and
    (((var c).some ((var c).mem (con c R₁.inside))).and
      ((apartD R₁.omega hg.wk hi.wk (var c)).and ((con c R₁.omega).some
        ((R₁.form (var c) (var c).wk).and
          (powerD ops hv.wk.wk (var c) (var c).wk hp.wk.wk hy.wk.wk))))))).existsV

theorem priceD (R₁ : Rules c W N) (ops : Operations L) (hv : T c R x) (hp : T c R y)
    (hy : T c R z) : D c R (fun u => Price R₁ ops (x u) (y u) (z u)) :=
  (con c R₁.omega).some (sumOverD ops
    (fun t : S.{u} × S.{u} × A => Term R₁ ops (x t.2.2) (y t.2.2) t.1)
      (var c).wk hy.wk.wk (termD R₁ ops hv.wk.wk.wk.wk.wk hp.wk.wk.wk.wk.wk
        (var c).wk.wk.wk (var c).wk (var c))).existsV

theorem counted (R₁ : Rules c W N) (h : Squares ops v d t) (s : Normalize.sub d W) :
    ∃ l : Finset (Site W), Fourth.Holds d l := by
  obtain ⟨y,hy,f,hf,u,_⟩ := h
  obtain ⟨k,e⟩ := N.enum _ hy
  have v : Counted V y d := ⟨_,hf,u⟩
  have p : Counted V (N.tick k) d := by
    simpa only [Counted,Injection,SetFunction,PSet.Mem.congr_right e] using v
  obtain ⟨l,_,q⟩ := getCount R₁ p s
  exact ⟨_,q⟩

end IU1795.Ordinary.Total
end
