import IU1772EventsPermit
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Events
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed Fusion.Diameters Fusion.Balls Fusion.Blocks Fusion.Accumulation Fusion.PaletteBound Fusion.Routes Fusion.Rooting Fusion.Patches
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable {P B W₀ R₀ Z₁ X₁ X₂ Y₁ Y₂ : ZFSet.{u}}


def Arrow (N r k I x y : ZFSet.{u}) :=
  ReadRows N x fun n _ _ s =>
    ReadRows N y fun j q m z => Step n j ∧ pair x q ∈ I ∧ Permit N r k s m z

def forest (N r O t k Y Z I : ZFSet.{u}) :=
  pairSep (fun x y => Arrow N r k I x y ∨ Arrow N r k I y x)
    (pool O r t Y Z) (pool O r t Y Z)

variable {α : Type (u+1)} {ctx : Env N α} {r' k' I' x' y' : α → ZFSet.{u}}

def arrowTest (W : Space N) (r : Slot ctx r') (k : Slot ctx k') (I : Slot ctx I')
    (x : Slot ctx x') (y : Slot ctx y') :
    Test ctx (fun v => Arrow N (r' v) (k' v) (I' v) (x' v) (y' v)) := by
  refine rowsTest W x (fun v n _ _ s =>
    ReadRows N (y' v) fun j q m z => Step n j ∧ pair (x' v) q ∈ I' v ∧
      Permit N (r' v) (k' v) s m z) ?_
  refine rowsTest W y.up.up.up.up (fun (v : ZFSet.{u} × ZFSet.{u} × ZFSet.{u} × ZFSet.{u} × α) j q m z =>
    Step v.2.2.2.1 j ∧ pair (x' v.2.2.2.2) q ∈ I' v.2.2.2.2 ∧
      Permit N (r' v.2.2.2.2) (k' v.2.2.2.2) v.1 m z) ?_
  exact (Test.and (Test.Step W Slot.new.up.up.up.up.up.up.up Slot.new.up.up.up) (Test.and (Test.edge W x.up.up.up.up.up.up.up.up Slot.new.up.up I.up.up.up.up.up.up.up.up) (permitTest W r.up.up.up.up.up.up.up.up k.up.up.up.up.up.up.up.up Slot.new.up.up.up.up Slot.new.up Slot.new)))

theorem forest_mem (d : Stock N r O t k Y Z) (im : I ∈ N) :
    forest N r O t k Y Z I ∈ N := by
  have W := d.space
  have v := (two (kmem d) im).cons d.rm
  exact relation W (pool_mem d) (pool_mem d) v _
    (Test.or (arrowTest W (parameter v 0).up.up (parameter v 1).up.up (parameter v 2).up.up Slot.new.up Slot.new) (arrowTest W (parameter v 0).up.up (parameter v 1).up.up (parameter v 2).up.up Slot.new Slot.new.up))

theorem arrow_read (e : Arrow N r k I (pack n p a s) (pack j q m z)) :
    Step n j ∧ pair (pack n p a s) q ∈ I ∧ Permit N r k s m z :=
  (rows_iff.mp (rows_iff.mp e).2.2.2.2).2.2.2.2

theorem forest_simple : Simple (pool O r t Y Z) (forest N r O t k Y Z I) := by
  refine ⟨fun _ g => mem_prod.mp (rel_sub g),?_⟩
  intro x hx
  have no : ¬ Arrow N r k I x x := by
    obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := pool_view hx
    intro h
    have a := (arrow_read h).1.1
    exact mem_asymm a a
  refine ⟨fun e => (rel_pair.mp e).2.2.elim no no,?_⟩
  intro y hy
  exact ⟨fun h => rel_pair.mpr ⟨hy,hx,(rel_pair.mp h).2.2.symm⟩,
    fun h => rel_pair.mpr ⟨hx,hy,(rel_pair.mp h).2.2.symm⟩⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Events
end
