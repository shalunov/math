import IU1772EastonList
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

theorem requests_dense (im : I ∈ M) (Y F : ZFSet.{u}) :
    DenseList T₀ (prod I Q₁) (requests b₀ hm hs I Y F) := by
  intro a m q
  obtain ⟨i,hi,p,ph,rfl⟩ := mem_prod.mp m
  let r : (Q₀).Conditions := ⟨p,ph⟩
  obtain ⟨z,k,l⟩ := decide (unite b₀ hm hs r q) F Y i
  obtain ⟨h,t⟩ := (below_join b₀ hm hs).mp k
  refine ⟨t₀ z,t,(requests_read b₀ hm hs im hi r (t₀ z)).mpr ⟨h₀ z,h,?_⟩⟩
  rwa [reunite]

theorem common_tail (h : Hyp M D L) (hn : Indexed M n) (rn : Regular M n)
    (sm : SmallIn M n Q₁) (idx : Indexed M T₁) (cl : ClosedAt T₀ n)
    {G : Set (P₀).Conditions} (g : Generic P₀ G)
    (u : I ∈ n) (ym : Y ∈ M) (fm : F ∈ M) :
    ∃ q ∈ t₀ '' G, ∀ i ∈ I, ∀ p : (Q₀).Conditions,
      ∃ r : (Q₀).Conditions, (Q₀).le r p ∧ Picks C₀ O₀ F Y i (unite b₀ hm hs r q).val := by
  have W := b₀.space
  have im := W.down hn.1 u
  have gen := b₀.project_generic (diff_mem W b₀.dom hm) (fun _ k => (mem_sdiff.mp k).1) g
  obtain ⟨q,l,d⟩ := generic_meet W hn.1 rn.1.1 idx cl (W.prod im (Q₀).carrier_mem)
    (joint_small W h hn rn u (Q₀).carrier_mem sm) (requests_mem b₀ hm hs im ym fm)
    (requests_dense b₀ hm hs im Y F) gen
  refine ⟨q,l,?_⟩
  intro i hi p
  obtain ⟨z,t,k⟩ := d _ (pair_mem_prod.mpr ⟨hi,p.property⟩)
  obtain ⟨r,b,w⟩ := (requests_read b₀ hm hs im hi p z).mp t
  exact ⟨r,b,decision_mono (unite_mono b₀ hm hs ((Q₀).refl r) k) w⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Easton
end
