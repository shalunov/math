import IU1772CropVertical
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

theorem decide_under {R' : ZFSet.{u}} (v : Vertical M C₁ O₁ S₁) (zm : Z ∈ M) (oz : OrdinalSet Z)
    (cz : c ∈ Z) (cov : CoversAt C₁ O₁ R' Fg x y c)
    (a : (S₁).Conditions) (az : Under a.val Z) :
    ∃ r, (S₁).le r a ∧ Under r.val Z ∧ Verdict C₁ O₁ R' x y r.val := by
  obtain ⟨am,al⟩ := (is_live W P Q d im B g₀ _).mp a.property
  obtain ⟨b,bm,_,sg,u,w,wm,wl,wa,wb⟩ := cov _ am al
  have wc := (is_live W P Q d im B g₀ _).mpr ⟨wm,wl⟩
  obtain ⟨q,qw,k⟩ := v ⟨_,wc⟩
  obtain ⟨r,_,ru,m⟩ := k Z zm oz
  have qc := ((is_live W P Q d im B g₀ _).mp q.property).1
  have rc := ((is_live W P Q d im B g₀ _).mp r.property).1
  have l := (slice_le W P Q d im B g₀ q.property wc).mp qw
  have ra := m _ am az ((Q₁).trans (p := ⟨_,qc⟩) (q := ⟨_,wm⟩) (r := ⟨_,am⟩) l wa)
  have rb := m _ bm (under_mono (oz.1 _ cz) u)
    ((Q₁).trans (p := ⟨_,qc⟩) (q := ⟨_,wm⟩) (r := ⟨_,bm⟩) l wb)
  exact ⟨r,(slice_le W P Q d im B g₀ r.property a.property).mpr ra,ru,
    decided_mono (P := Q₁) (s := ⟨_,rc⟩) (r := ⟨_,bm⟩) rb sg⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Crop
end
