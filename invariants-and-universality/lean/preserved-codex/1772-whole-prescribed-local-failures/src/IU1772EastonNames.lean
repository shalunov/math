import IU1772EastonHead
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
variable (B : GroundZF M)

include B in
theorem head_name (h : Hyp M D L) (hn : Indexed M n) (rn : Regular M n)
    (sm : SmallIn M n Q₁) (idx : Indexed M T₁) (cl : ClosedAt T₀ n)
    {G : Set (P₀).Conditions} (g : Generic P₀ G)
    (u : I ∈ n) (ym : Y ∈ M) (fm : f ∈ extension P₀ G) (fn : IsFunc I Y f) :
    ∃ Z : Code Q₀, Z.get (h₀ '' G) = f := by
  have W := b₀.space
  have im := W.down hn.1 u
  have xm := W.prod im ym
  obtain ⟨F,m,_,r⟩ := reading P₀ B g xm fm
  obtain ⟨q,t,d⟩ := common_tail b₀ hm hs h hn rn sm idx cl g u ym m
  obtain ⟨Z,v⟩ := reify Q₀ B xm (reduced_mem b₀ hm hs xm m q) rel_sub
  refine ⟨Z,ZFSet.ext ?_⟩
  intro x
  rw [v (b₀.project_generic hm hs g) x]
  constructor
  · rintro ⟨p,a,z⟩
    obtain ⟨k,_,j⟩ := rel_pair.mp z
    exact (r _ k).mpr ((hit_read g).mp ⟨_,unite_filter b₀ hm hs g a t,j⟩)
  intro e
  obtain ⟨i,k,y,l,rfl⟩ := mem_prod.mp (fn.1 e)
  obtain ⟨p,a,s⟩ := head_meets b₀ hm hs g (W.down im k) ym m q (d i k)
  have j := unite_filter b₀ hm hs g a t
  rcases s with ⟨z,w,hz⟩|s
  · have ez := (r _ (pair_mem_prod.mpr ⟨k,w⟩)).mpr ((hit_read g).mp ⟨_,j,hz⟩)
    rw [(fn.2 i k).unique e ez]
    exact ⟨p,a,rel_pair.mpr ⟨pair_mem_prod.mpr ⟨k,w⟩,p.property,hz⟩⟩
  obtain ⟨b,bg,yb⟩ := (r _ (pair_mem_prod.mpr ⟨k,l⟩)).mp e
  obtain ⟨c,_,ct,cb⟩ := g.directed j bg
  exact (s _ l _ c.property ct ⟨_,b.property,cb,yb⟩).elim
end MixedBV.Ground.Relative.Native.Signed.Fusion.Easton
end
