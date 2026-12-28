import IU1772FlipsStable
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Flips
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

theorem singleton_small (W : Space M) (nm : n ∈ M) (on' : OrdinalSet n)
    (dn : D ∈ n) (hi : i ∈ D) (jm : j ∈ M) : SmallIn M n {j} := by
  have dm := W.down nm dn
  have im := W.down dm hi
  exact ⟨D,dn,on'.sub dn,_,W.prod (singleton_mem W jm) (singleton_mem W im),
    one_inj'⟩
  where
  one_inj' : Injects {j} D (prod {j} {i}) := by
    refine ⟨⟨?_,?_⟩,fun _ _ _ k l => (mem_singleton.mp (pair_mem_prod.mp k).1).trans
      (mem_singleton.mp (pair_mem_prod.mp l).1).symm⟩
    · intro x hx
      obtain ⟨a,ha,b,hb,rfl⟩ := mem_prod.mp hx
      exact pair_mem_prod.mpr ⟨ha,(mem_singleton.mp hb).symm ▸ hi⟩
    exact fun _ h => ⟨_,pair_mem_prod.mpr ⟨h,mem_singleton.mpr rfl⟩,
      fun _ k => mem_singleton.mp (pair_mem_prod.mp k).2⟩

theorem column_tier (W : Space M) (dn : D ∈ n) (c : Capacity M n t e)
    (je : j ∈ e) : Tier M e t t {j} (prod {j} n) := by
  have nm := c.lower.idx.1
  have tm := c.lower.tm
  have ot := c.upper.reg.1.1
  have jm := W.down c.upper.tm je
  have sm := singleton_small W tm ot c.lower.nt dn jm
  have h : SmallIn M t n := ⟨n,c.lower.nt,c.lower.reg.1.1,identity_below W nm fun _ k => k⟩
  refine ⟨single_sub je,?_,sm,?_⟩
  · intro w l
    obtain ⟨x,k,y,m,rfl⟩ := mem_prod.mp l
    exact pair_mem_prod.mpr ⟨k,ot.1 _ c.lower.nt _ m⟩
  intro k ke
  have v := payload_mem' W tm (W.prod (singleton_mem W jm) nm) (W.down c.upper.tm ke)
  exact ⟨v,small_sub W tm h v (fun _ l => (pair_mem_prod.mp (payload_iff.mp l).2).2)⟩

theorem column_lock (out : j ∉ a) : Lock (a ∪ {j}) (f ∪ prod {j} n) a f := by
  have lift (x) (h : x ∈ a) (y) (k : pair x y ∈ f ∪ prod {j} n) : pair x y ∈ f := by
    rcases mem_union.mp k with w|w
    · exact w
    exact (out (mem_singleton.mp (pair_mem_prod.mp w).1 ▸ h)).elim
  exact ⟨fun _ h => mem_union.mpr (.inl h),fun _ h => mem_union.mpr (.inl h),
    fun x h y k _ w => ⟨fun l => ⟨lift x h w l.1,lift y k w l.2⟩,fun l =>
      ⟨mem_union.mpr (.inl l.1),mem_union.mpr (.inl l.2)⟩⟩⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Flips
end
