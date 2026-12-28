import IU1772CompactGeneric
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
variable (π : El I → P.Conditions) (α β φ : El I → ZFSet.{u})
local notation "data₀" => fun k => pair (Subtype.val (π k)) (pair (α k) (β k))
local notation "data₁" => fun k => pair (pair (Subtype.val (π k)) (pair (α k) (β k))) (φ k)

theorem extract (m : p₁ ∈ C₁) :
    p ∈ P.carrier ∧ pair a b ∈ (Q₀).carrier ∧ f ∈ Short M n (entries e t) := by
  obtain ⟨v,w⟩ := pair_mem_prod.mp (Prefix.bounded d m)
  obtain ⟨l,r⟩ := pair_mem_prod.mp v
  exact ⟨l,r,w⟩

theorem coordinates (im' : I ∈ M) (m : ∀ k, data₁ k ∈ C₁)
    (ev : Encoded M data₁) :
    Encoded M (fun k => (π k).val) ∧ Encoded M α ∧ Encoded M φ := by
  have l (k) := extract W P hn ht hy d im (m k)
  obtain ⟨before,marks⟩ := unpack W im' (A₀).carrier_mem (short_ground d)
    (v₁ := data₀) (v₂ := φ)
    (fun k => pair_mem_prod.mpr ⟨(π k).property,(l k).2.1⟩) (fun k => (l k).2.2) ev
  obtain ⟨prep,graph⟩ := unpack W im' P.carrier_mem (Q₀).carrier_mem
    (v₁ := fun k => (π k).val) (v₂ := fun k => pair (α k) (β k))
    (fun k => (π k).property) (fun k => (l k).2.1) before
  have b (k) := rel_pair.mp (show pair (α k) (β k) ∈ first M n t Y from (l k).2.1)
  have a := (unpack W im' (short_mem W hn ht) hy.1 (v₁ := α) (v₂ := β)
    (fun k => (b k).1) (fun k => (b k).2.1) graph).1
  exact ⟨prep,a,marks⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Compact
end
