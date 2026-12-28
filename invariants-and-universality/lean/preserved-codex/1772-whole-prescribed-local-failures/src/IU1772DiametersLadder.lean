import IU1772BranchesFixedProduct
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Diameters
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}


def points (r C : ZFSet.{u}) := slice ∅ r ∪ slice C C
def ladder (r C F : ZFSet.{u}) :=
  pairSep (fun c x => ∃ b ∈ r, pair c b ∈ F ∧ ∃ j ∈ b, x = pair ∅ j) C (points r C)

theorem left_point (C : ZFSet.{u}) (xr : x ∈ r) : pair ∅ x ∈ points r C :=
  mem_union.mpr (.inl (slice_iff.mpr ⟨_,xr,rfl⟩))

theorem right_point (r : ZFSet.{u}) (hc : c ∈ C) : pair C c ∈ points r C :=
  mem_union.mpr (.inr (slice_iff.mpr ⟨_,hc,rfl⟩))

variable (d : Palette N r O C H F)
include d

theorem zr : (∅ : ZFSet.{u}) ∈ r := digits_sub d.digits d.sing.1 (d.digits.mem 0)

theorem nonzero : C ≠ ∅ := by
  obtain ⟨c,hc,_⟩ := d.diagonal _ (zr d)
  exact fun e => notMem_empty c (e ▸ hc)

theorem left_side (x : ZFSet.{u}) : ¬ Tip C (pair ∅ x) := by
  rintro ⟨_,_,e⟩
  exact nonzero d (pair_inj.mp e).1.symm

theorem ladder_layout : BranchesFixed.Layout (points r C) C (ladder r C F) := by
  refine ⟨fun _ k => right_point _ k,?_⟩
  intro c _ x h
  obtain ⟨_,p,_,_,_,j,_,rfl⟩ := rel_pair.mp h
  exact ⟨p,left_side d j⟩

theorem point_mem : points r C ∈ N := by
  have W := d.space
  have cm := W.down d.rm d.cr
  exact W.union (slice_mem W (empty_mem W d.rm) d.rm) (slice_mem W cm cm)

theorem point_count : EqualSize N (points r C) r := by
  have W := d.space
  have o := d.sing.1.1.1
  have m := point_mem d
  have em := empty_mem W d.rm
  have l := slice_mem W em d.rm
  refine bernstein W m d.rm (restrict_below W m (W.prod d.rm d.rm) d.rm ?_ d.square)
    (compose_injections W d.rm l m (EqualSize.reverse W l d.rm (slice_eq W em d.rm))
      (identity_below W l (fun _ h => mem_union.mpr (.inl h))))
  intro x h
  rcases mem_union.mp h with u|u
  · obtain ⟨_,p,rfl⟩ := slice_iff.mp u
    exact pair_mem_prod.mpr ⟨zr d,p⟩
  obtain ⟨_,p,rfl⟩ := slice_iff.mp u
  exact pair_mem_prod.mpr ⟨d.cr,o.1 _ d.cr _ p⟩

theorem ladder_mem : ladder r C F ∈ N := by
  have W := d.space
  have v := (two d.fm (empty_mem W d.rm)).cons d.rm
  exact relation W (W.down d.rm d.cr) (point_mem d) v _
    (Test.someIn W (parameter v 0).up.up (Test.and (Test.edge W Slot.new.up.up Slot.new (parameter v 1).up.up.up) (Test.someIn W Slot.new (Test.pairIs W (parameter v 2).up.up.up.up Slot.new Slot.new.up.up))))
end MixedBV.Ground.Relative.Native.Signed.Fusion.Diameters
end
