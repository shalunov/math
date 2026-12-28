import IU1772CutSitesReflect
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.CutSites
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack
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

theorem projects_le {a b : (Q₁).Conditions} {p q : P.Conditions}
    (ha : pair a.val p.val ∈ F₁) (hb : pair b.val q.val ∈ F₁) (v : (Q₁).le a b) :
    P.le p q := by
  obtain ⟨x,hx,f,u⟩ := (projects_iff W P Q d im (q := a) (p := p)).mp ha
  obtain ⟨y,hy,l,w⟩ := (projects_iff W P Q d im (q := b) (p := q)).mp hb
  have ma := a.property
  have mb := b.property
  change pair a.val b.val ∈ O₁ at v
  rw [u] at ma v
  rw [w] at mb v
  exact ((together_le W P Q p.property hx q.property hy).mp ((stage_order d ma mb).mp v).1).1

theorem is_live (a : ZFSet.{u}) :
    a ∈ (S₁).carrier ↔ a ∈ C₁ ∧ Live Fg a := by
  rw [member P Q₁ B F₂ g₀]
  apply and_congr_right
  intro m
  constructor
  · rintro ⟨p,u,h⟩
    obtain ⟨b,_,f,v⟩ := (projects_iff W P Q d im (q := ⟨a,m⟩) (p := p)).mp h
    exact ⟨_,f,v,_,b,rfl,(mem_filterSet P G p).mpr u⟩
  rintro ⟨x,f,rfl,p,b,rfl,h⟩
  rw [filterSet,mem_range] at h
  obtain ⟨z,rfl⟩ := h
  exact ⟨z.val,z.property,(projects_iff W P Q d im (q := ⟨_,m⟩) (p := z.val)).mpr
    ⟨b,(pair_mem_prod.mp (pair_mem_prod.mp (Prefix.bounded d m)).1).2,f,rfl⟩⟩

theorem slice_le {a b : ZFSet.{u}} (ma : a ∈ (S₁).carrier) (mb : b ∈ (S₁).carrier) :
    pair a b ∈ (S₁).orderCode ↔ pair a b ∈ O₁ :=
  Quotient.order P Q₁ B F₂ g₀ (p := ⟨a,ma⟩) (q := ⟨b,mb⟩)
end MixedBV.Ground.Relative.Native.Signed.Fusion.CutSites
end
