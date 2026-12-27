import PartPowers1795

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

variable {l : Finset (Site W)} {p : S.{u}} {q : ℝ} (D₁ : Coordinates R₁ ops U)

theorem readPower (hv : v ∈ U) (hn : n ∈ O) (good : R₁.good n d) (hs : Fourth.Holds d l)
    (hq : 2 < q) (eq : L.val p = q/2) (u : PowerTerm ops v n d p t) :
    L.val t = singleTerm R₁ q (D₁.val v) l := by
  obtain ⟨k,e⟩ := N.enum _ hn
  obtain ⟨x,_,a,y,_,b,z,_,g,m,_,h,r⟩ := u
  have formula : L.val m = L.val x * L.val z := ops.mul.2.2 _ _ _ h
  rw [readSquares D₁ hv hs a,ops.inv.2.2 _ _ g,natRead R₁.down e b] at formula
  have pos : 0 ≤ L.val m := by
    rw [formula]
    exact mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  rw [exponent L ops _ _ _ r pos (by rw [eq]; linarith),formula,eq,singleTerm,scaleSquare R₁ _ e good hs]

theorem writePower (hv : v ∈ U) (hn : n ∈ O) (good : R₁.good n d) (hd : d ∈ V)
    (hs : Fourth.Holds d l) (count : Counted V (N.tick l.card) d)
    (hp : p ∈ X) (hq : 2 < q) (eq : L.val p = q/2) :
    ∃ z ∈ X, PowerTerm ops v n d p z ∧ L.val z = singleTerm R₁ q (D₁.val v) l := by
  obtain ⟨k,e⟩ := N.enum _ hn
  obtain ⟨x,hx,a,_⟩ := writeSquares D₁ hv hd hs count
  obtain ⟨y,hy,b,_⟩ := natAt ops c R₁.down e
  obtain ⟨z,hz,g,_⟩ := reciprocal ops hy
  obtain ⟨m,hm,h,_⟩ := calculate ops.mul hx hz
  obtain ⟨t,ht,r,_⟩ := calculate ops.pow hm hp
  have u : PowerTerm ops v n d p t := ⟨_,hx,a,_,hy,b,_,hz,g,_,hm,h,r⟩
  exact ⟨_,ht,u,readPower D₁ hv hn good hs hq eq u⟩

end IU1795.Ordinary.Total
end
