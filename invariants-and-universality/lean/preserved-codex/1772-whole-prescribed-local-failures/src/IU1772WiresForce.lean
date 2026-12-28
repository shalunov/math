import IU1772WiresWindow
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

include g₀ in
theorem force_window (s : i ⊆ e) (o : OrdinalSet i) (hx : x ∈ t) (hz : z ∈ t)
    {p : P.Conditions} (pg : p ∈ G) (a : pair (pair p.val b) f ∈ C₁)
    (h : Actual M (extension P G) n t (N₁.get G) x z) :
    ∃ r ∈ G, P.le r p ∧ pair (pair r.val b) f ∈ C₁ ∧
      One M C₁ O₁ U₁ t (pair (pair r.val b) f) (image x z) := by
  obtain ⟨xz,j,jt,u,l⟩ := h
  obtain ⟨q,qg,m⟩ := ((heights_read P B ht N₁).2.2 _ g₀ _ jt _ hz).mpr l
  obtain ⟨r,rg,rp,rq⟩ := g₀.directed pg qg
  obtain ⟨ar,_⟩ := Quotient.swap W P Q d im s o p.property r.property rp a
  have bb := (pair_mem_prod.mp (pair_mem_prod.mp (Prefix.bounded d a)).1).2
  have rb : pair r.val b ∈ (A₀).carrier := pair_mem_prod.mpr ⟨r.property,bb⟩
  have fs := (pair_mem_prod.mp (Prefix.bounded d a)).2
  have xz' := pair_mem_prod.mpr ⟨hx,hz⟩
  have nm := (Code.args_names (Code.old B P ht) N₁).more
    (checkName_mem P (B.basic.checkFragment P) (W.pairing (W.down ht jt) (W.down ht hz)))
    (hereditary_checkName P (pair j z))
  have ev : pair (pair x z) (pair r.val b) ∈ R₁ := by
    exact rel_pair.mpr ⟨xz',rb,split_iff.mpr
      ⟨W.down P.carrier_mem r.property,W.down Q.carrier_mem bb,
        (window_iff W ht hx hz r.property).mpr ⟨xz,j,jt,u,by
          exact rel_pair.mpr ⟨(rel_pair.mp m).1,r.property,
            force_mono B (traceFormula (ground_space P B)).code nm rq (rel_pair.mp m).2.2⟩⟩⟩⟩
  refine ⟨r,rg,rp,ar,(image_iff W ht hx hz).mpr ⟨xz,?_⟩⟩
  exact pos_yes (P := Q₁) (p := ⟨_,ar⟩) (rel_pair.mpr
    ⟨xz',ar,split_iff.mpr ⟨W.down (A₀).carrier_mem rb,W.down (short_ground d) fs,ev⟩⟩)
end MixedBV.Ground.Relative.Native.Signed.Fusion.Wires
end
