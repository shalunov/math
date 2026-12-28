import IU1772CropGrow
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

theorem extend_graph (s : i ⊆ e) (oi : OrdinalSet i) (m : p₁ ∈ C₁)
    (cm : c ∈ M) (ct : c ⊆ t) (sc : SmallIn M n c) :
    ∃ g, let q := pair (pair p (pair (a ∪ c) g)) f
         q ∈ C₁ ∧ pair q p₁ ∈ O₁ := by
  obtain ⟨a₀,fs,ei,_⟩ := (stage_iff d im s).mp m
  obtain ⟨pm,bm⟩ := pair_mem_prod.mp a₀
  obtain ⟨g,gm,l⟩ := grow W hn ht hy d.reg bm cm ct sc
  have cp : pair p (pair (a ∪ c) g) ∈ C₀ := pair_mem_prod.mpr ⟨pm,gm⟩
  have le := (together_le W P Q₀ pm gm pm bm).mpr ⟨P.refl ⟨_,pm⟩,l⟩
  have v := assemble d (im := im) s oi cp fs ei
    (fun _ _ _ _ k _ _ w => ⟨_,_,m,le,fun _ h => h,k,w⟩)
  exact ⟨g,v,(stage_order d v m).mpr ⟨le,fun _ h => h⟩⟩

theorem pad (s : i ⊆ e) (oi : OrdinalSet i) (idx : Indexed M n) (m : p₁ ∈ C₁) :
    ∃ g, let q := pair (pair p (pair (a ∪ touch f t) g)) f
         q ∈ C₁ ∧ pair q p₁ ∈ O₁ := by
  obtain ⟨_,fm,sf⟩ := short_iff.mp (pair_mem_prod.mp (Prefix.bounded d m)).2
  exact extend_graph W P hn ht hy d im s oi m (touch_mem W fm ht)
    (fun _ k => (mem_sep.mp k).1) (touch_small W idx d.reg.1.1 ht fm sf)
end MixedBV.Ground.Relative.Native.Signed.Fusion.Crop
end
