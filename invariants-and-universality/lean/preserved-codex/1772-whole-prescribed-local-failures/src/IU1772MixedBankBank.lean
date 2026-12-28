import IU1772MixedBankLinks
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.MixedBank
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
def Factors (M D U A R : ZFSet.{u}) :=
  ∀ i ∈ D, ∃ j ∈ M, ∃ P : InternalForcing M, Link U A R i j P

theorem bank_of_factors (W : Space M) (dm : D ∈ M) (um : U ∈ M) (am : A ∈ M) (rm : R ∈ M)
    (f : Factors M D U A R) : Bank M D U A R := by
  refine ⟨W,dm,um,am,rm,?_,?_⟩
  · intro i x hi hx l
    obtain ⟨_,_,P,tag,le⟩ := f i hi
    obtain ⟨x,m,rfl⟩ := (tag x).mp (fiber_iff.mpr ⟨hx,l⟩)
    exact (le x m x m).mpr (P.refl ⟨x,m⟩)
  intro i x y z hi hx hy hz l p q e g
  obtain ⟨_,_,P,tag,le⟩ := f i hi
  obtain ⟨x,m,rfl⟩ := (tag x).mp (fiber_iff.mpr ⟨hx,l⟩)
  obtain ⟨y,k,rfl⟩ := (tag y).mp (fiber_iff.mpr ⟨hy,p⟩)
  obtain ⟨z,b,rfl⟩ := (tag z).mp (fiber_iff.mpr ⟨hz,q⟩)
  exact (le x m z b).mpr (P.trans (p := ⟨x,m⟩) (q := ⟨y,k⟩) (r := ⟨z,b⟩)
    ((le x m y k).mp e) ((le y k z b).mp g))

variable (b₀ : Bank M D U A R) (km : K ∈ M)
local notation "U₁" => rangeSet D U K
local notation "A₁" => domain M D U A S F K
local notation "R₁" => order M D U R S F K
variable (sm : S ∈ M) (fm : F ∈ M)

def Assigned (M D S K F : ZFSet.{u}) :=
  ∀ i ∈ D, i ∉ S → ∃ P : InternalForcing M, P.carrier ⊆ K ∧
    pair i (pair P.carrier P.orderCode) ∈ F ∧
    ∀ q, pair i q ∈ F → q = pair P.carrier P.orderCode

include b₀ km in
theorem factors (p : Assigned M D S K F) : Factors M D U₁ A₁ R₁ := by
  intro i hi
  by_cases l : i ∈ S
  · exact ⟨D,b₀.dom,b₀.site hi,stopped b₀ km hi l⟩
  obtain ⟨P,s,x,y⟩ := p i hi l
  exact ⟨i,b₀.space.down b₀.dom hi,P,continued b₀ km hi l P s x y⟩

include b₀ km sm fm in
theorem mixed (p : Assigned M D S K F) : Bank M D U₁ A₁ R₁ :=
  bank_of_factors b₀.space b₀.dom (range_mem b₀ km) (domain_mem b₀ sm fm km)
    (order_mem b₀ sm fm km) (factors b₀ km p)
end MixedBV.Ground.Relative.Native.Signed.Fusion.MixedBank
end
