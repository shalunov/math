import IU1772PlantingPath
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Planting
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed Fusion.Diameters Fusion.Balls Fusion.Blocks Fusion.Accumulation Fusion.PaletteBound Fusion.Routes Fusion.Rooting Fusion.Patches Fusion.Events Fusion.Sprouts
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable {P B W₀ R₀ Z₁ X₁ X₂ Y₁ Y₂ : ZFSet.{u}}


def Begin (N F H K x u : ZFSet.{u}) :=
  ReadRows N u fun n q m s => pair x n ∈ F ∧ pair x m ∈ K ∧ pair x s ∈ H ∧ n = ∅ ∧ q = x

def Hop (N F P H K I x u y v : ZFSet.{u}) :=
  ReadRows N v fun n q m s => pair y n ∈ F ∧ pair y m ∈ K ∧ pair y s ∈ H ∧
    y ≠ x ∧ pair y x ∈ P ∧ pair u q ∈ I

def graph (N O r F P H K I X : ZFSet.{u}) :=
  span N O (prod r X) (pairSep (Begin N F H K) r X)
    (pairSep (fun a b => ComparePairs N a b (Hop N F P H K I)) (prod r X) (prod r X))

variable (d : Tree N r O t k Y Z I) (mkp : Marking N r O t D F P U A H K)
include d mkp

theorem start_mem : pairSep (Begin N F H K) r (Events.pool O r t Y Z) ∈ N := by
  have W := d.space
  have v := ((two mkp.km (empty_mem W d.rm)).cons mkp.hm).cons mkp.fm
  refine relation W d.rm (Events.pool_mem d.toStock) v _ ?_
  refine rowsTest W Slot.new (fun (a : ZFSet.{u} × ZFSet.{u} × ZFSet.{u}) n q m s =>
    pair a.2.1 n ∈ F ∧ pair a.2.1 m ∈ K ∧ pair a.2.1 s ∈ H ∧ n = ∅ ∧ q = a.2.1) ?_
  exact (Test.and (Test.edge W Slot.new.up.up.up.up.up Slot.new.up.up.up (parameter v 0).up.up.up.up.up.up) (Test.and (Test.edge W Slot.new.up.up.up.up.up Slot.new.up (parameter v 2).up.up.up.up.up.up) (Test.and (Test.edge W Slot.new.up.up.up.up.up Slot.new (parameter v 1).up.up.up.up.up.up) (Test.and (Test.eq Slot.new.up.up.up (parameter v 3).up.up.up.up.up.up) (Test.eq Slot.new.up.up Slot.new.up.up.up.up.up)))))

theorem hop_mem :
    pairSep (fun a b => ComparePairs N a b (Hop N F P H K I))
      (prod r (Events.pool O r t Y Z)) (prod r (Events.pool O r t Y Z)) ∈ N := by
  have W := d.space
  have v := (((two mkp.km d.im).cons mkp.hm).cons mkp.pm).cons mkp.fm
  have l := W.prod d.rm (Events.pool_mem d.toStock)
  refine relation W l l v _ ?_
  refine cmpTest W Slot.new.up Slot.new (fun _ => Hop N F P H K I) ?_
  refine rowsTest W Slot.new (fun (a : ZFSet.{u} × ZFSet.{u} × ZFSet.{u} × ZFSet.{u} × ZFSet.{u} × ZFSet.{u} × ZFSet.{u}) n q m s =>
    pair a.2.1 n ∈ F ∧ pair a.2.1 m ∈ K ∧ pair a.2.1 s ∈ H ∧
    a.2.1 ≠ a.2.2.2.1 ∧ pair a.2.1 a.2.2.2.1 ∈ P ∧ pair a.2.2.1 q ∈ I) ?_
  exact (Test.and (Test.edge W Slot.new.up.up.up.up.up Slot.new.up.up.up (parameter v 0).up.up.up.up.up.up.up.up.up.up) (Test.and (Test.edge W Slot.new.up.up.up.up.up Slot.new.up (parameter v 3).up.up.up.up.up.up.up.up.up.up) (Test.and (Test.edge W Slot.new.up.up.up.up.up Slot.new (parameter v 2).up.up.up.up.up.up.up.up.up.up) (Test.and (Test.not (Test.eq Slot.new.up.up.up.up.up Slot.new.up.up.up.up.up.up.up)) (Test.and (Test.edge W Slot.new.up.up.up.up.up Slot.new.up.up.up.up.up.up.up (parameter v 1).up.up.up.up.up.up.up.up.up.up) (Test.edge W Slot.new.up.up.up.up.up.up Slot.new.up.up (parameter v 4).up.up.up.up.up.up.up.up.up.up))))))

theorem graph_mem : graph N O r F P H K I (Events.pool O r t Y Z) ∈ N := by
  exact span_mem d.space d.om (d.space.prod d.rm (Events.pool_mem d.toStock)) (start_mem d mkp) (hop_mem d mkp)

end MixedBV.Ground.Relative.Native.Signed.Fusion.Planting
end
