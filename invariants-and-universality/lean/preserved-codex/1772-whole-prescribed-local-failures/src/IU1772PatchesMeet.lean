import IU1772RootingProduct
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Patches
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed Fusion.Diameters Fusion.Balls Fusion.Blocks Fusion.Accumulation Fusion.PaletteBound Fusion.Routes Fusion.Rooting
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable {P B W₀ R₀ Z₁ X₁ X₂ Y₁ Y₂ : ZFSet.{u}}


def patch (N O X E x : ZFSet.{u}) := ZFSet.sep (fun y => Meets N O X E x y) X

theorem patch_iff : y ∈ patch N O X E x ↔ y ∈ X ∧ Meets N O X E x y := mem_sep

theorem patch_mem (W : Space N) (om : O ∈ N) (xm : X ∈ N) (em : E ∈ N) (m : x ∈ N) :
    patch N O X E x ∈ N := by
  have v := ((two em m).cons xm).cons om
  exact sep_mem W xm v _
    (meetsTest W (parameter v 0) (parameter v 1) (parameter v 2) (parameter v 3) input)

theorem patch_self (W : Space N) (o : Digits O) (xm : X ∈ N) (h : x ∈ X) :
    x ∈ patch N O X E x := patch_iff.mpr ⟨h,_,o.mem 0,zero_walk W xm h⟩

theorem same_patch (W : Space N) (o : Digits O) (xm : X ∈ N) (s : Simple X E)
    (a : pair x y ∈ E) : patch N O X E x = patch N O X E y := by
  obtain ⟨hx,hy⟩ := pair_mem_prod.mp (mem_prod.mpr (s.1 _ a))
  ext z
  simp only [patch_iff,meets_iff W o xm]
  exact and_congr_right fun _ => ⟨fun h => chain (Routes.edge hy hx (((s.2 _ hx).2 _ hy).mp a)) h,
    fun h => chain (Routes.edge hx hy a) h⟩

def front (N O X E x : ZFSet.{u}) :=
  pairSep (fun i y => Relative.Walk N X E i x y) O X

theorem front_mem (W : Space N) (om : O ∈ N) (xm : X ∈ N) (em : E ∈ N) (m : x ∈ N) :
    front N O X E x ∈ N := by
  have v := (two em m).cons xm
  exact relation W om xm v _
    (Test.Walk W (parameter v 0).up.up (parameter v 1).up.up Slot.new.up (parameter v 2).up.up Slot.new)

theorem patch_union :
    patch N O X E x = collect X O (front N O X E x) := by
  ext y
  rw [patch_iff,collect_iff]
  exact and_congr_right fun hy => ⟨fun ⟨i,io,k⟩ => ⟨_,io,rel_pair.mpr ⟨io,hy,k⟩⟩,
    fun ⟨i,io,k⟩ => ⟨_,io,(rel_pair.mp k).2.2⟩⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Patches
end
