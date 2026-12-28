import IU1772CropStrip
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
local notation "b₀" => pair p (pair (a ∩ Z) (links a b Z))
local notation "b₁" => cropped e t p a b f Z

theorem crop_graph (zm : Z ∈ M) (m : p₀ ∈ C₀) :
    b₀ ∈ C₀ ∧ pair p₀ b₀ ∈ O₀ := by
  obtain ⟨pm,h⟩ := pair_mem_prod.mp m
  obtain ⟨s,am,sa,bm,k⟩ := (first_iff hy).mp h
  have cm := inter_mem W am zm
  have lm := inter_mem W bm (W.prod cm cm)
  have r : a ∩ Z ⊆ a := fun _ l => (mem_inter.mp l).1
  have v : pair (a ∩ Z) (links a b Z) ∈ (Q₀).carrier := by
    refine (first_iff hy).mpr ⟨fun _ l => s (r l),cm,small_sub W hn sa cm r,lm,
      fun _ l => (mem_inter.mp l).2,fun x l => (links_at l l).mpr (k.2.1 x (r l)),?_⟩
    exact fun x l y u e => (links_at u l).mpr (k.2.2 x (r l) y (r u) ((links_at l u).mp e))
  refine ⟨pair_mem_prod.mpr ⟨pm,v⟩,(together_le W P Q₀ pm h pm v).mpr
    ⟨P.refl ⟨_,pm⟩,rel_pair.mpr ⟨h,v,(cmp_iff am bm cm lm).mpr ⟨r,?_⟩⟩⟩⟩
  exact fun _ l _ u => (links_at l u).symm

theorem crop_below (zm : Z ∈ M) (m : p₁ ∈ C₁) (k : b₁ ∈ C₁) : pair p₁ b₁ ∈ O₁ :=
  (stage_order d m k).mpr
    ⟨(crop_graph W P hn ht hy zm (pair_mem_prod.mp (Prefix.bounded d m)).1).2,strip_sub⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Crop
end
