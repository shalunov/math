import IU1772CutSitesProduct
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

def Actual (M N n t H x z : ZFSet.{u}) :=
  x ∈ z ∧ ∃ j ∈ t, Index M n t x j ∧ TraceAt N t H j z

theorem read_window (s : i ⊆ e) (o : OrdinalSet i) (hx : x ∈ t) (hz : z ∈ t)
    (a : (S₁).Conditions) (y : Yes C₁ O₁ U₁ (pair x z) a.val) :
    Actual M (extension P G) n t (N₁.get G) x z := by
  have rh := heights_read P B ht N₁
  have r := lifted_mem W P Q d.nm ht rh.1
  have m := pull_mem W (W.prod ht ht) (Q₁).carrier_mem r
  obtain ⟨b,l,sign⟩ := decide_dense W P Q d im B g₀ s o m (W.down ht hx) (W.down ht hz) a
  have ba := (slice_le W P Q d im B g₀ b.property a.property).mp l
  obtain ⟨bm,p,pg,bp⟩ := (member P Q₁ B F₂ g₀).mp b.property
  obtain ⟨c,k,v,h⟩ := sign.resolve_right (y _ bm ba)
  obtain ⟨q,hq⟩ := parts W P Q d im ⟨c,k⟩
  have cq := (projects_iff W P Q d im (q := ⟨c,k⟩) (p := q)).mpr hq
  have qg := g₀.upward pg (projects_le W P Q d im (a := ⟨_,bm⟩) (b := ⟨c,k⟩)
    (p := p) (q := q) bp cq v)
  obtain ⟨b,hb,f,eq⟩ := hq
  change c = _ at eq
  rw [eq] at h
  have h' := (split_iff.mp (rel_pair.mp h).2.2).2.2
  have h'' := (split_iff.mp (rel_pair.mp h').2.2).2.2
  obtain ⟨l,j,jt,a,w⟩ := (window_iff W ht hx hz q.property).mp h''
  exact ⟨l,j,jt,a,(rh.2.2 _ g₀ _ jt _ hz).mp ⟨q,qg,w⟩⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Wires
end
