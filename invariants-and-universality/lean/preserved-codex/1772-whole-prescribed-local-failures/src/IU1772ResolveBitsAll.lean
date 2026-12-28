import IU1772ResolveBitsLater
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

theorem decide_all (h : Hyp M D L) (sc : Scale M D L X) (dn : D ∈ n) (id : j ∈ D)
    (idx : Indexed M n) (cl : ExactClosed S₁ n) (sh : Shaped Cs)
    (ix : Indexed Np Cs) (hm : H ∈ M) (sm : SmallIn M n H) (p : (L₀).Conditions) :
    ∃ q, (L₀).le q p ∧ ∀ x ∈ H, ∀ y, Mark q.val y → Decided Cl Ol T₃ (pair x y) q.val := by
  have inc := ground_subset_extension P (B.basic.checkFragment P) g₀
  have m (a : (L₀).Conditions) := ((low_mem V₀ S₁ zm₀ _).mp a.property).1
  have car (a : (L₀).Conditions) := ((is_live W P Q₀ d im B g₀ _).mp (m a)).1
  have idx' := Indexed.sub V₀ ix (L₀).carrier_mem
    (fun _ k => ((low_mem V₀ S₁ zm₀ _).mp k).1)
  refine all_later L₀ V₀ (inc hn) d.reg.1.1 dn id h.cf.1 (limit_scale h sc) idx'
    (low_exact V₀ S₁ zm₀ sh cl) (inc (ticket_code d im)) (inc hm)
    (fun _ l => sh _ ((low_mem V₀ S₁ zm₀ _).mp l).1) ?_ ?_ p
  · intro p q pq y k
    have a := car p
    have b := car q
    have l := (slice_le W P Q₀ d im B g₀ (m p) (m q)).mp ((low_le V₀ S₁ zm₀ _ _).mp pq)
    obtain ⟨u,_,f,_,r⟩ := mem_prod.mp (Prefix.bounded d a)
    obtain ⟨v,_,g,_,w⟩ := mem_prod.mp (Prefix.bounded d b)
    rw [r] at a l ⊢
    rw [w] at b l k
    exact mark.mpr (((stage_order d a b).mp l).2 (mark.mp k))
  intro a f l
  obtain ⟨_,fm,sf⟩ := short_iff.mp (pair_mem_prod.mp (Prefix.bounded d (car ⟨_,l⟩))).2
  have u := small_pairs W h idx d.reg (W.union hm fm) (small_union W hn d.reg hm fm sm sf)
  have v := W.prod hm fm
  refine ⟨inc v,transfer_small inc (small_sub W hn u v ?_)⟩
  intro z k
  obtain ⟨x,xh,y,yf,rfl⟩ := mem_prod.mp k
  exact pair_mem_prod.mpr ⟨mem_union.mpr (.inl xh),mem_union.mpr (.inr yf)⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.ResolveBits
end
