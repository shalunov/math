import IU1772CompactCoordinates
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Compact
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop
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
theorem graph_floor (zm : Z ∈ M)
    (m : p₀ ∈ C₀) (k : pair q (pair c g) ∈ C₀)
    (l : pair p₀ (pair q (pair c g)) ∈ O₀) (sub : c ⊆ Z)
    (rr : r ∈ P.carrier) (rq : pair r q ∈ P.orderCode) :
    pair (pair r (pair (a ∩ Z) (links a b Z))) (pair q (pair c g)) ∈ O₀ := by
  have cm := (crop_graph W P hn ht hy zm m).1
  have y := (pair_mem_prod.mp cm).2
  obtain ⟨qm,u⟩ := pair_mem_prod.mp k
  have ind := restrict_graph W P hn ht hy m k l
  have s : c ⊆ a ∩ Z := fun _ v => mem_inter.mpr ⟨ind.1 v,sub v⟩
  obtain ⟨_,am,_,bm,_⟩ := (first_iff hy).mp y
  obtain ⟨_,gm,_,em,_⟩ := (first_iff hy).mp u
  exact (together_le W P Q₀ rr y qm u).mpr ⟨rq,
    rel_pair.mpr ⟨y,u,(cmp_iff am bm gm em).mpr ⟨s,
      fun _ v _ w => (links_at (s v) (s w)).trans (ind.2 _ v _ w)⟩⟩⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Compact
end
