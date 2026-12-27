import PrimeGuestOrder1795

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

/-- One internally given list at a time. The clock and the genuine line of all
ordinary Dedekind cuts are fixed before the list. The quantifier over listed
hosts is inside each omission, after the choice of the completed guest. -/
def OneGuest (M : Hull.{u}) (V : S.{u}) (κ θ : Cardinal.{u}) :=
  Minimum M V κ θ ∧ HasContinuum M V κ ∧ Nonempty (Clock (segment M ℵ₀)) ∧
    ∀ N : Clock (segment M ℵ₀), ∃ X, ∃ L : Line V N X, ∃ ops : Operations L,
      (∃ p ∈ X, L.val p = 4) ∧
      ∀ T, Family V N (segment M κ) T → shorter V T (segment M (2 ^ κ)) →
        PrimeWithOrder V N (segment M θ) T 2 ∧
        (∀ q : ℕ, q.Prime → PrimeWithOrder V N (segment M θ) T q) ∧
        ∀ p ∈ X, 2 < L.val p → RealGuest ops p (segment M θ) T

theorem oneGuest (wr : WeightResult M V κ θ)
    (laws : Size.Laws M θ) (reg : Register M V θ (labels θ) R₀)
    (order : ∀ N : Clock (segment M ℵ₀), ∃ Q, OrderCode V N Q)
    (thresh : ∀ N : Clock (segment M ℵ₀), ∃ Γ, Thresholds V N Γ)
    (finite : FiniteSupports c) (line : ∀ N : Clock (segment M ℵ₀), CodedLine V N) :
    OneGuest M V κ θ := by
  obtain ⟨Rl,hR,all,bij,_⟩ := wr.ordinary
  refine ⟨wr.prior.prior.donor.minimum,⟨_,hR,all,bij⟩,finite.1,fun N => ?_⟩
  obtain ⟨Q,hq⟩ := order N
  obtain ⟨Γ,th⟩ := thresh N
  obtain ⟨X,L,ops,u⟩ := real_finite_spaces_17_9_5 finite line N
  obtain ⟨a,ha,j⟩ := (ops.fn.2 _ (ratIn N (4:ℚ))).1
  refine ⟨_,L,ops,⟨_,ha,by simpa using ops.atRat _ _ j⟩,fun T fam short => ?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,banked,⟨_,idx⟩,emb,_,law,pr,model⟩ := u _ fam short
  have prime := primeWithOrder wr laws reg hq banked idx emb law pr
  exact ⟨prime 2 Nat.prime_two,prime,fun _ hp l =>
    realGuest wr laws reg hq th banked idx emb law model hp l⟩

end IU1795.Ordinary.Density
end
