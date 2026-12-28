import IU1772AdmissibleFilter
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Admissible
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode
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
variable {G : Set (P₀).Conditions} 
variable (om : O ∈ M) (o : Digits O) (am : A ∈ M)
variable (cm : χ ∈ M) (lm : κ ∈ M) (sm : s ∈ M)
local notation "X₁" => bundle (Ψ j K C A₁)
local notation "φ₀" => StationCode.code (Data.space d₀) om o
local notation "Φ₀" => Statement (Data.space d₀) φ₀ (InternalForcing.carrier P₀)
  (InternalForcing.orderCode P₀) O A n t X₁ j χ (prod χ χ) κ s (prod e t) R₀

include lbl B am cm lm sm in
theorem entry (z : CollectionZF M)
    (p : Capacity M n t e)
    (je : j ∈ e) (k : K ∈ books M D₁ t) (mc : C ∈ M) :
    ∃ F ∈ M, Φ₀ F := by
  have W := d₀.space
  have a₁ : bundle A₁ ∈ M := bundle_mem W
    (ground_inputs d₀ hi lbl hn ht hy (empty_book (U := D₁) W ht)) (empty_mem W ht)
  have em := p.upper.tm
  have jm := W.down em je
  have xm : X₁ ∈ M := config_mem W ht a₁ (A₀).order_mem (host_mem W ht (A₀).carrier_mem)
    jm (books_iff.mp k).2.1 mc
  exact exists_statement W B o om am hn ht xm jm cm (W.prod cm cm) lm sm (W.prod em ht)
    (trimTable_mem W (P₀).carrier_mem hn ht em) P₀ z
end MixedBV.Ground.Relative.Native.Signed.Fusion.Admissible
end
