import IU1772EastonSmallSets
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Easton
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
def SubsetAgreement (M Z N n : ZFSet.{u}) :=
  ∀ X ∈ M, SmallIn M n X → ∀ Y, Y ⊆ X → (Y ∈ Z ↔ Y ∈ N)

theorem regular_agreement (W : Space N) (mz : M ⊆ N) (agr : SequenceAgreement M Z N n)
    (nm : n ∈ M) (r : Regular M n) (s : Regular Z n) : Regular N n := by
  have a : Cof N n n := by
    obtain ⟨f,fm,p⟩ := r.2.2.1
    refine ⟨r.1.1,⟨_,mz fm,p⟩,?_⟩
    rintro I l ⟨k,t,h⟩
    exact s.2.2.2 _ l ⟨_,(agr _ l _ nm _ h.1).mpr t,h⟩
  refine ⟨⟨r.1.1,?_⟩,a⟩
  rintro I l ⟨f,k,b⟩
  exact a.2.2 _ l (inverse_cofinal W (mz nm) l k b)

variable (b₀ : Bank M D U A R) (hm : H ∈ M) (hs : H ⊆ D)
local notation "P₀" => Bank.forcing b₀
local notation "Q₀" => Bank.left b₀ hm hs
local notation "T₀" => Bank.right b₀ hm
local notation "h₀" => Bank.project b₀ hm hs
local notation "t₀" => Bank.project b₀ (diff_mem (Bank.space b₀) (Bank.dom b₀) hm)
  (fun _ a => And.left (mem_sdiff.mp a))
local notation "C₀" => InternalForcing.carrier P₀
local notation "O₀" => InternalForcing.orderCode P₀
local notation "Q₁" => InternalForcing.carrier Q₀
local notation "Q₂" => InternalForcing.orderCode Q₀
local notation "T₁" => InternalForcing.carrier T₀
variable (B : GroundZF M)
include B in
theorem distributivity (h : Hyp M D L) (hn : Indexed M n) (rn : Regular M n)
    (sm : SmallIn M n Q₁) (idx : Indexed M T₁) (cl : ClosedAt T₀ n)
    {G : Set (P₀).Conditions} (g : Generic P₀ G)
    (dn : D ∈ n) (hi : i ∈ D) :
    let Z := extension Q₀ (h₀ '' G)
    let N := extension P₀ G
    SequenceAgreement M Z N n ∧ SubsetAgreement M Z N n ∧
    (Regular Z n → Regular N n) := by
  intro Z N
  have W := b₀.space
  have gj := b₀.project_generic hm hs g
  have k := cut_filter b₀ hm hs B g
  have v := generic_space B g
  have mn := ground_subset_extension P₀ (B.basic.checkFragment P₀) g
  have mz := ground_subset_extension Q₀ (B.basic.checkFragment Q₀) gj
  have a : SequenceAgreement M Z N n := by
    intro I u Y m f fn
    refine ⟨fun t => subset_lift B g gj k (W.prod (W.down hn.1 u) m) t fn.1,?_⟩
    intro fm
    obtain ⟨q,w⟩ := head_name b₀ hm hs B h hn rn sm idx cl g u m fm fn
    exact w ▸ q.mem _
  exact ⟨a,fun _ xm t _ s => ⟨fun u => subset_lift B g gj k xm u s,
    fun u => small_sets W v (generic_space B gj) mn mz a hn.1 dn hi xm t u s⟩,
    regular_agreement v mn a hn.1 rn⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Easton
end
