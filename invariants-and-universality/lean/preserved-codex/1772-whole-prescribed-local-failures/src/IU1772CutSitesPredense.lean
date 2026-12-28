import IU1772CutSitesDense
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

theorem small_targets (it : Indexed M t) (rt : Regular M t) (nt : n ∈ t)
    (a : (Q₁).Conditions) : ∃ z ∈ t, Under a.val z := by
  obtain ⟨p,b,u,f,k⟩ := parts W P Q₀ d im a
  have l := Prefix.bounded d a.property
  rw [k] at l ⊢
  exact bound_data W it rt nt hy u (pair_mem_prod.mp l).2

theorem predense (s : i ⊆ e) (o : OrdinalSet i)
    (rm : K ∈ M) (xm : x ∈ M) (ym : y ∈ M)
    (ic : Indexed Np (S₁).carrier) (nx : Next Np n t) (cc : ChainCondition S₁ t) :
    ∃ A ∈ Np, Below Np A n ∧ (∀ b ∈ A, b ∈ (S₁).carrier ∧ Verdict C₁ O₁ K x y b) ∧
      ∀ a ∈ (S₁).carrier, ∃ b ∈ A, ∃ w ∈ (S₁).carrier, pair w a ∈ O₁ ∧ pair w b ∈ O₁ := by
  have U := generic_space B g₀
  have inc := ground_subset_extension P (B.basic.checkFragment P) g₀
  have tr : Transitive Np := fun _ h _ l => U.down h l
  have v := (((two (inc (Q₁).carrier_mem) (inc (Q₁).order_mem)).cons (inc rm)).cons
    (inc xm)).cons (inc ym)
  obtain ⟨X,m,l⟩ := select U ic.1 v (verdictTest tr (parameter v 3) (parameter v 4)
    (parameter v 2) (parameter v 1) (parameter v 0) input)
  obtain ⟨A,am,k,p,_,q⟩ := maximal_exists (P := S₁) U ic (inc ht) nx cc m
    (fun _ z => ((l _).mp z).1)
  refine ⟨A,am,k,fun _ b => (l _).mp (p b),?_⟩
  intro a ma
  obtain ⟨b,ba,r⟩ := decide_dense W P Q₀ d im B g₀ s o rm xm ym ⟨a,ma⟩
  obtain ⟨c,m',no⟩ := q _ ((l _).mpr ⟨b.property,r⟩)
  obtain ⟨w,wc,wb,wu⟩ := of_not_not no
  have z := (S₁).trans (p := ⟨w,wc⟩) (q := b) (r := ⟨a,ma⟩) wb ba
  exact ⟨c,m',w,wc,(slice_le W P Q₀ d im B g₀ wc ma).mp z,
    (slice_le W P Q₀ d im B g₀ wc ((l _).mp (p m')).1).mp wu⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.CutSites
end
