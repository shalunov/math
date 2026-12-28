import IU1772FamiliesProduct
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

theorem fresh_point (W : Space M) (h : Hyp M D L) (c : Capacity M n t e)
    (bm : b ∈ M) (gm : g ∈ M) (v : Tier M e t n b g) :
    ∃ z ∈ n, ∀ j, pair j z ∉ g := by
  have en := c.index W
  obtain ⟨i,hi,_,k⟩ := lower_size W h c.lower.idx c.lower.reg en c.upper.idx bm gm v
  have nm := c.lower.idx.1
  have im := W.down nm hi
  have ig := indexed_below W (indexed_part W c.lower.idx c.lower.reg.1.1 hi) gm k
  have p := two bm gm
  let R := pairSep (fun z w => ∃ j ∈ b, w = pair j z) n g
  have m : R ∈ M := relation W nm gm p _
    (Test.someIn W (parameter p 0).up.up (Test.pairIs W Slot.new Slot.new.up.up Slot.new.up))
  by_contra! bad
  apply c.lower.reg.1.2 _ hi
  refine compose_injections W nm gm im (thin_relation W nm ig m ?_ ?_) k
  · intro z hz
    obtain ⟨j,l⟩ := bad z hz
    exact ⟨_,l,rel_pair.mpr ⟨hz,l,j,(pair_mem_prod.mp (v.2.1 l)).1,rfl⟩⟩
  intro x y w q r
  obtain ⟨_,_,_,_,u⟩ := rel_pair.mp q
  obtain ⟨_,_,_,_,p⟩ := rel_pair.mp r
  exact (pair_inj.mp (u.symm.trans p)).2

theorem one_point (W : Space M) (dn : D ∈ n) (hi : i ∈ D) (c : Capacity M n t e)
    (je : j ∈ e) (zt : z ∈ t) : Tier M e t n {j} {pair j z} := by
  have hm := empty_mem W c.lower.idx.1
  have sm := SmallIn.empty hm (c.lower.reg.1.1.sub dn) dn
  exact insert_tier W (W.down c.lower.idx.1 dn) dn hi c.lower.idx.1 c.lower.reg
    c.lower.tm c.upper.tm (blank hm (c.lower.reg.1.1.sub dn) dn
      (fun _ l => (notMem_empty _ l).elim) sm) je zt (fun _ => notMem_empty _)

theorem attach_lock (out : j ∉ b) :
    Lock (b ∪ {j}) (g ∪ {pair j z}) b g := by
  have lift (x) (h : x ∈ b) (y) (k : pair x y ∈ g ∪ {pair j z}) : pair x y ∈ g := by
    rcases mem_union.mp k with w|w
    · exact w
    exact (out ((pair_inj.mp (mem_singleton.mp w)).1 ▸ h)).elim
  exact ⟨fun _ h => mem_union.mpr (.inl h),fun _ h => mem_union.mpr (.inl h),
    fun x h y k _ w => ⟨fun l => ⟨lift x h w l.1,lift y k w l.2⟩,fun l =>
      ⟨mem_union.mpr (.inl l.1),mem_union.mpr (.inl l.2)⟩⟩⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Flips
end
