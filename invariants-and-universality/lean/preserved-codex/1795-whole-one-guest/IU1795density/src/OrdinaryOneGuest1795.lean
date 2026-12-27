import OneGuest1795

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

variable {Pos : Type u} [Preorder Pos] {e₀ : Presentation Pos B} {flag : Bool}

/-- The ordinary universe is the valuation on the given generic set throughout.
The Cohen alternatives supply the continuum and initiality statements. The
arbitrary Boolean case requires the continuum test on this very universe. -/
def GuestBySets (e₀ : Presentation Pos B) (κ θ : Cardinal.{u}) (flag : Bool) :=
  ∀ᶠ M in club, (M.Countable → ∃ g, GenericSet M Pos g) ∧
    ∀ g, GenericSet M Pos g → Bridge e₀ κ θ M g ∧
      (flag = true → HasContinuum M (IU1794.Extension.Internal.Ordinary.U M Pos g) κ ∧
        SetInitial (IU1794.Extension.Internal.Ordinary.U M Pos g) (segment M θ)) ∧
      (flag = true ∨ HasContinuum M (IU1794.Extension.Internal.Ordinary.U M Pos g) κ →
        OneGuest M (IU1794.Extension.Internal.Ordinary.U M Pos g) κ θ)

theorem guestBySets (size : ℵ₀ ≤ θ) (h : Extended e₀ κ θ flag) :
    GuestBySets e₀ κ θ flag := by
  unfold Extended at h
  unfold GuestBySets
  filter_upwards [h,radiusClub e₀ κ θ,thresholdsClub e₀ κ θ,lawsClub e₀ κ θ,
    indexClub e₀ κ θ (labels θ) (labelSize size)] with M w rad thr laws r
  refine ⟨w.1,fun g hg => ?_⟩
  obtain ⟨b,co,u⟩ := w.2 _ hg
  refine ⟨b,co,fun guard => ?_⟩
  obtain ⟨wr,F,same,G,m,l,c,z,_,line⟩ := u guard
  obtain ⟨_,reg⟩ := r F G m l _ same
  have down := ordinalDown wr.prior.prior.donor.minimum.omega
  exact oneGuest wr (laws F G m l) reg (fun N => rad F G m l _ same N down)
    (fun N => thr F G m l _ same N down) z line

open scoped Ordinal

/-- §17.9.5, One guest omitted by the whole list. Both forcing alternatives
with Boolean, exact prime exponent and real Banach guests in each ordinary
valuation. The Banach conclusion includes the coded Clarkson inequality. -/
theorem ordinary_one_guest_17_9_5 :
    ((∀ a : Cardinal.{u}, ℵ₀ ≤ a → 2 ^ a = Order.succ a) →
      let k := (ℵ_ ω₁ : Cardinal.{u})
      IU1794.Extension.Internal.Ordinary.CohenCase k (ℵ_ ω) ∧
        GuestBySets (regular (Add k)) k (ℵ_ ω) true) ∧
    (∀ κ : Cardinal.{u}, κ.IsSingular → κ.IsStrongLimit → ℵ₀ < κ.ord.cof →
      let t := theta κ.ord.cof
      (∀ (B : Type u) [CompleteBooleanAlgebra B], #(Index B (Color κ)) = κ →
        BooleanCase B κ t ∧ GuestBySets (positive B) κ t false) ∧
      IU1794.Extension.Internal.Ordinary.CohenCase κ t ∧ GuestBySets (regular (Add κ)) κ t true) := by
  obtain ⟨jump,all⟩ := ordinary_scalar_line_17_9_5.{u}
  constructor
  · intro hg
    obtain ⟨a,w⟩ := jump hg
    exact ⟨a,guestBySets (aleph0_le_aleph _) w⟩
  intro κ hk hs hc
  obtain ⟨b,a,w⟩ := all κ hk hs hc
  have size := hc.le.trans (mu_le_theta κ.ord.cof)
  refine ⟨fun B _ h => ?_,a,guestBySets size w⟩
  obtain ⟨u,z⟩ := b B h
  exact ⟨u,guestBySets size z⟩

end IU1795.Ordinary.Density
end
