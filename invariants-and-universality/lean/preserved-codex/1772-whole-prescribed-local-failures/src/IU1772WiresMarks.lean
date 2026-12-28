import IU1772WiresForce
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Wires
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
variable (W : Space M) (P Q : InternalForcing M)
    (d : Iteration (together W P Q) n t e R B₀ V Γ) (im : i ∈ M)
local notation "Q₁" => Prefix.stage d im
local notation "C₁" => InternalForcing.carrier Q₁
local notation "O₁" => InternalForcing.orderCode Q₁
local notation "F₁" => Quotient.graph M C₁ (InternalForcing.carrier P)
variable (B : GroundZF M) {G : Set P.Conditions} (g₀ : Generic P G)
local notation "F₂" => graph_mem W (InternalForcing.carrier_mem Q₁) (InternalForcing.carrier_mem P)
local notation "S₁" => slice P Q₁ B F₂ g₀
local notation "Fg" => filterSet P G
local notation "A₀" => together W P Q
variable (ht : t ∈ M) (N₁ : Code P)
local notation "T₁" => heights P B ht N₁
local notation "R₁" => lifted W P Q n t T₁
local notation "U₁" => pull M (prod t t) C₁ R₁
local notation "J₀" => Space.down W (Iteration.em d)
variable (s : i ⊆ e) (o : OrdinalSet i) (ji : j ∈ i) (jk : pair j K ∈ B₀)
local notation "jm" => J₀ (s ji)
local notation "Q₂" => Prefix.stage d jm
local notation "Cⱼ" => InternalForcing.carrier Q₂
local notation "Oⱼ" => InternalForcing.orderCode Q₂
local notation "Wⱼ" => wire M (prod t t) Cⱼ R j
local notation "Gⱼ" => guest M t Cⱼ K
local notation "Hⱼ" => pull M (prod t t) Cⱼ R₁
include o jk B g₀ in
theorem read_mark (eq : Wⱼ = Hⱼ)
    (a₀ : pair a f ∈ C₁) (l : Live Fg (pair a f))
    (hx : x ∈ t) (hz : z ∈ t) (k : pair j (image x z) ∈ f) :
    Actual M (extension P G) n t (N₁.get G) x z := by
  have la := field_pair.mp l
  have sj : j ⊆ i := o.1 _ ji
  have r := restrict_stage d s jm (o.sub ji) sj a₀
  have m := (is_live W P Q d jm B g₀ _).mpr ⟨r,field_pair.mpr la⟩
  have on := (((stage_iff d im s).mp a₀).2.2.2 _ ji _ jk _
    (shapes.mpr (.inl ⟨_,hx,_,hz,rfl⟩)) k).1
  have y := ((image_iff W ht hx hz).mp on).2
  rw [eq] at y
  exact read_window W P Q d jm B g₀ ht N₁ (d.ord.1 _ (s ji)) (o.sub ji) hx hz ⟨_,m⟩ y
end MixedBV.Ground.Relative.Native.Signed.Fusion.Wires
end
