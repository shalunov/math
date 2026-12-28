import IU1772CropPad
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Crop
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires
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
local notation "W₁" => windows M (InternalForcing.carrier P) n t T₁

include W in
theorem window_down (hx : x ∈ t) (hz : z ∈ t) {r p : P.Conditions} (rq : P.le r p)
    (k : pair (pair x z) p.val ∈ W₁) : pair (pair x z) r.val ∈ W₁ := by
  obtain ⟨xz,j,jt,u,m⟩ := (window_iff W ht hx hz p.property).mp k
  have nm := (Code.args_names (Code.old B P ht) N₁).more
    (checkName_mem P (B.basic.checkFragment P) (W.pairing (W.down ht jt) (W.down ht hz)))
    (hereditary_checkName P (pair j z))
  exact (window_iff W ht hx hz r.property).mpr ⟨xz,j,jt,u,
    rel_pair.mpr ⟨(rel_pair.mp m).1,r.property,
      force_mono B (traceFormula (ground_space P B)).code nm rq (rel_pair.mp m).2.2⟩⟩

theorem at_prep (hx : x ∈ t) (hz : z ∈ t) {p : P.Conditions}
    (m : pair (pair p.val b) f ∈ C₁) :
    pair (pair x z) (pair (pair p.val b) f) ∈ U₁ ↔ pair (pair x z) p.val ∈ W₁ := by
  have k := pair_mem_prod.mp (Prefix.bounded d m)
  have h := pair_mem_prod.mp k.1
  constructor
  · intro u
    exact (split_iff.mp (rel_pair.mp (split_iff.mp (rel_pair.mp u).2.2).2.2).2.2).2.2
  intro u
  have a := pair_mem_prod.mpr ⟨hx,hz⟩
  have l : pair (pair x z) (pair p.val b) ∈ R₁ := rel_pair.mpr ⟨a,k.1,
    split_iff.mpr ⟨W.down P.carrier_mem h.1,W.down Q.carrier_mem h.2,u⟩⟩
  exact rel_pair.mpr ⟨a,m,split_iff.mpr
    ⟨W.down (A₀).carrier_mem k.1,W.down (short_ground d) k.2,l⟩⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Crop
end
