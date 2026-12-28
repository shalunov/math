import IU1772ResolveBitsDense
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.ResolveBits
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards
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

local notation "T₃" => tickets M (raw M (InternalForcing.carrier A₀) n t e) V t
  (InternalForcing.orderCode A₀) B₀ Γ O₁ (entries e t) C₁
local notation "V₀" => generic_space B g₀
variable (zm : Z ∈ M)
local notation "zm₀" => ground_subset_extension P (ModelsGround.checkFragment P (GroundZF.basic B)) g₀ zm
local notation "L₀" => lowOrder V₀ S₁ zm₀
local notation "Cl" => InternalForcing.carrier L₀
local notation "Ol" => InternalForcing.orderCode L₀
variable (ji : j ∈ i) (jk : pair j K ∈ B₀)
local notation "jm" => Space.down W (Iteration.em d) (se ji)
local notation "Qⱼ" => Prefix.stage d jm
local notation "Cⱼ" => InternalForcing.carrier Qⱼ
local notation "Oⱼ" => InternalForcing.orderCode Qⱼ
local notation "Gⱼ" => guest M t Cⱼ K
local notation "Mⱼ" => graph_mem W (InternalForcing.carrier_mem Qⱼ) (InternalForcing.carrier_mem P)
local notation "Sⱼ" => slice P Qⱼ B Mⱼ g₀
local notation "task" => pair (pair j (image x Z)) (pair j (image y w))
include oi jk in
theorem solve (x₀ : x ∈ t) (y₀ : y ∈ t) (z₀ : Z ∈ t) (w₀ : w ∈ t)
    (dec : ∀ a : (Sⱼ).Conditions, Under a.val Z →
      ∃ r, (Sⱼ).le r a ∧ Under r.val Z ∧ Verdict Cⱼ Oⱼ Gⱼ x y r.val)
    (k : pair a f ∈ Cl) (r : Decided Cl Ol T₃ task (pair a f)) :
    Verdict Cⱼ Oⱼ Gⱼ x y (pair a (trim j t f)) := by
  have full (u) (u' : u ∈ Cl) := ((is_live W P Q₀ d im B g₀ _).mp
    ((low_mem V₀ S₁ zm₀ _).mp u').1).1
  let p : (L₀).Conditions := ⟨_,k⟩
  obtain ⟨v,vp,q⟩ := ticket_dense W P hn ht hy d im B g₀ se oi zm ji jk x₀ y₀ z₀ w₀ dec p
  have yes := r.resolve_right (fun no => no _ v.property vp
    ⟨_,v.property,(L₀).refl v,q⟩)
  have hit : Hit C₁ O₁ T₃ task (pair a f) := by
    obtain ⟨b,m,l,u⟩ := yes
    have i := (low_mem V₀ S₁ zm₀ _).mp k
    have j' := (low_mem V₀ S₁ zm₀ _).mp m
    exact ⟨b,full _ m,(slice_le W P Q₀ d im B g₀ i.1 j'.1).mp
      ((low_le V₀ S₁ zm₀ p ⟨_,m⟩).mp l),u⟩
  obtain ⟨b,m,_,ver,le⟩ := (ticket_hit d im (se ji) jk x₀ z₀ y₀ w₀ (full _ k)).mp hit
  have la := restrict_stage d se jm (oi.sub ji) (oi.1 _ ji) (full _ k)
  have u := horizontal d im se jm (oi.1 _ ji) (full _ k) la m le
  exact decided_mono (P := Qⱼ) (s := ⟨_,la⟩) (r := ⟨_,m⟩) u ver
end MixedBV.Ground.Relative.Native.Signed.Fusion.ResolveBits
end
