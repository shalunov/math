import IU1772SiteFamilySupply
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.SiteFamily
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
variable (d₀ : Data M D L V T E J X Y) (hi : i ∈ D) (lbl : Labels L V T E i n t e)
local notation "P₀" => Bank.site (Data.bank d₀) hi
variable (B : GroundZF M)
variable (hn : n ∈ M) (ht : t ∈ M) {Y' : ZFSet.{u}} (hy : Pow M (prod t t) Y')
local notation "Q₀" => firstOrder (Data.space d₀) hn ht hy
local notation "A₀" => together (Data.space d₀) P₀ Q₀

local notation "A₁" => fixed (e := e) d₀ hi hn ht hy ∅
local notation "H₀" => host M t (InternalForcing.carrier A₀)
local notation "Ψ" => Placement.enlarged M t (InternalForcing.orderCode A₀) H₀
local notation "D₁" => raw M (InternalForcing.carrier A₀) n t e
local notation "R₀" => trimTable M (InternalForcing.carrier P₀) n t e
local notation "H₁" => Ample M L (InternalForcing.carrier P₀) (prod e t) (bundle A₁)

variable (om : O ∈ M) (o : Digits O) (am : A ∈ M)
local notation "φ" => StationCode.code (Data.space d₀) om o
local notation "Steps₀" => Stages (Data.space d₀) φ L (InternalForcing.carrier P₀)
  (InternalForcing.orderCode P₀) (InternalForcing.carrier A₀) O A n t (bundle A₁)
  (InternalForcing.orderCode A₀) H₀ R₀ e D₁
local notation "Layout₀" => Layout (Data.space d₀) φ L (InternalForcing.carrier P₀)
  (InternalForcing.orderCode P₀) (InternalForcing.carrier A₀) O A n t e
  (InternalForcing.carrier Q₀) (InternalForcing.orderCode Q₀) (InternalForcing.orderCode A₀)
local notation "Next₀" => Continuation (Data.space d₀) φ L (InternalForcing.carrier P₀)
  (InternalForcing.orderCode P₀) O A n t e
local notation "From" => Anchored (Data.space d₀) φ L (InternalForcing.carrier P₀)
  (InternalForcing.orderCode P₀) (InternalForcing.carrier A₀) O A n t (bundle A₁)
  (InternalForcing.orderCode A₀) H₀ R₀ e
local notation "Allowed" => Data.choices M D L V T E X Y
local notation "Ord₀" => Data.ordering M D L V T E X Y
local notation "Res" => reservoir X Y
local notation "Loc" => Location (Data.space d₀) φ L V T E Res Allowed Ord₀ O A
local notation "Fam" => Family (Data.space d₀) φ (D \ S) L V T E Res Allowed Ord₀ O A

include hi lbl hn ht hy in
theorem recover (out : i ∉ S) (f : Fam F) :
    ∃ B₀ Ω R Γ, ∃ d : Iteration A₀ n t e R B₀ Ω Γ,
      let Q := Prefix.stage d d.em
      From B₀ Ω R ∧ pair i (pair Q.carrier Q.orderCode) ∈ F ∧
      (∀ q, pair i q ∈ F → q = pair Q.carrier Q.orderCode) := by
  obtain ⟨Z,_,U,_,b,l,w⟩ := f i (mem_sdiff.mpr ⟨hi,out⟩)
  obtain ⟨B₀,Ω,R,Γ,d,k,rfl,rfl⟩ := (SiteCode.interpreted d₀ hi lbl hn ht hy).mp
    ((location_iff d₀ hi lbl).mp l)
  exact ⟨B₀,Ω,R,Γ,d,k,b,w⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.SiteFamily
end
