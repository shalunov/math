import IU1772RectangleMarksBanner
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.RectangleMarks
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
variable (W : Space M) (P : InternalForcing M)
    (hn : n ∈ M) (ht : t ∈ M) (hy : Pow M (prod t t) Y)
    (d : Iteration (together W P (firstOrder W hn ht hy)) n t e R B₀ V Γ) (im : i ∈ M)
local notation "Q₁" => Prefix.stage d im
local notation "C₁" => InternalForcing.carrier Q₁
local notation "O₁" => InternalForcing.orderCode Q₁
local notation "F₁" => Quotient.graph M C₁ (InternalForcing.carrier P)
variable (B : GroundZF M) {G : Set P.Conditions} (g₀ : Generic P G)
local notation "F₂" => graph_mem W (InternalForcing.carrier_mem Q₁) (InternalForcing.carrier_mem P)
local notation "S₁" => slice P Q₁ B F₂ g₀
local notation "Fg" => filterSet P G
local notation "Q₀" => firstOrder W hn ht hy
local notation "Np" => extension P G
local notation "A₀" => together W P Q₀
local notation "C₀" => InternalForcing.carrier A₀
local notation "O₀" => InternalForcing.orderCode A₀
local notation "H₀" => host M t C₀
local notation "H₁" => pull M (prod t t) C₁ H₀
local notation "p₀" => pair p (pair a b)
local notation "p₁" => pair p₀ f
variable (se : i ⊆ e) (oi : OrdinalSet i)
local notation "Cs" => InternalForcing.carrier S₁
local notation "Os" => InternalForcing.orderCode S₁
local notation "Rs" => roster d im

theorem fresh_banner (k : p₁ ∈ Cs) (u : p₁ ∈ Rs) :
    Banner Cs Os Rs t p₁ := banner_old (P := S₁) k u

include se oi in
theorem guard (h : Hyp M D L) (idx : Indexed M n)
    (k : p₁ ∈ Cs) (u : Banner Cs Os Rs t p₁)
    (pa : touch f t ⊆ a) (safe : Safeguard Cs t a f) (sep : Separate Cs t a f) :
    ∃ q ∈ Cs, pair q p₁ ∈ Os ∧ Marked Cs Os Rs t q := by
  obtain ⟨m,live⟩ := (is_live W P Q₀ d im B g₀ _).mp k
  have r := (stage_iff d im se).mp m
  obtain ⟨sub,am,sa,_⟩ := (first_iff hy).mp (pair_mem_prod.mp r.1).2
  obtain ⟨v,y⟩ := padded_marks d im se oi h idx m am sa
  have q := (is_live W P Q₀ d im B g₀ _).mpr ⟨v,field_pair.mpr (field_pair.mp live)⟩
  have z := (slice_le W P Q₀ d im B g₀ q k).mpr y
  refine ⟨_,q,z,banner_extend (P := S₁) k q z u ?_,_,_,_,_,rfl,touches_extra pa,
    rectangular r.2.2.1 sub,?_,?_⟩
  · intro x xr
    rcases mem_union.mp xr with m|m
    · exact .inl m
    obtain ⟨j,_,w,_,rfl,_,z,_,rfl,_⟩ := mem_pairSep.mp m
    exact .inr (field_pair.mpr (field_pair.mpr rfl))
  · exact fun _ _ _ v xt => safe _ _ _ (original xt v) xt
  exact fun _ _ h k => sep _ _ (uses_iff.mp h) (uses_iff.mp k)
end MixedBV.Ground.Relative.Native.Signed.Fusion.RectangleMarks
end
