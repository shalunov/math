import IU1772RoutesProduct
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Rooting
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed Fusion.Diameters Fusion.Balls Fusion.Blocks Fusion.Accumulation Fusion.PaletteBound Fusion.Routes
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}


def BaseAt (N O r D x y : ZFSet.{u}) :=
  Meets N O r D y x ∧ ∀ z ∈ y, ¬ Meets N O r D z x

def AtLevel (N O r D x y i : ZFSet.{u}) :=
  BaseAt N O r D x y ∧ Relative.Walk N r D i y x ∧ ∀ j ∈ i, ¬ Relative.Walk N r D j y x

variable {α : Type (u+1)} {ctx : Env N α} {O' r' D' x' y' i' : α → ZFSet.{u}}

def meetsTest (W : Space N) (O : Slot ctx O') (r : Slot ctx r') (D : Slot ctx D')
    (x : Slot ctx x') (y : Slot ctx y') :
    Test ctx (fun v => Meets N (O' v) (r' v) (D' v) (x' v) (y' v)) :=
  (Test.someIn W O (Test.Walk W r.up D.up Slot.new x.up y.up))

def baseTest (W : Space N) (O : Slot ctx O') (r : Slot ctx r') (D : Slot ctx D')
    (x : Slot ctx x') (y : Slot ctx y') :
    Test ctx (fun v => BaseAt N (O' v) (r' v) (D' v) (x' v) (y' v)) :=
  (Test.and (meetsTest W O r D y x) (Test.every W y (Test.not (meetsTest W O.up r.up D.up Slot.new x.up))))

def levelTest' (W : Space N) (O : Slot ctx O') (r : Slot ctx r') (D : Slot ctx D')
    (x : Slot ctx x') (y : Slot ctx y') (i : Slot ctx i') :
    Test ctx (fun v => AtLevel N (O' v) (r' v) (D' v) (x' v) (y' v) (i' v)) :=
  (Test.and (baseTest W O r D x y) (Test.and (Test.Walk W r D i y x) (Test.every W i (Test.not (Test.Walk W r.up D.up Slot.new y.up x.up)))))

theorem lowest (d : LimitBase N r O) (xr : x ∈ r) :
    ∃ y ∈ r, ∃ i ∈ O, AtLevel N O r D x y i := by
  have ex : ∃ y ∈ r, Meets N O r D y x :=
    ⟨_,xr,_,d.digits.mem 0,zero_walk d.space d.rm xr⟩
  obtain ⟨y,⟨yr,m,l⟩,_⟩ := d.sing.1.1.1.least ex
  obtain ⟨i,⟨io,v,w⟩,_⟩ := d.digits.1.least (d := fun i => Relative.Walk N r D i y x) m
  exact ⟨_,yr,_,io,⟨m,l⟩,v,w⟩

theorem shift_base (d : LimitBase N r O) (s : Simple r D)
    (k : pair x y ∈ D) (p : BaseAt N O r D x z) : BaseAt N O r D y z := by
  obtain ⟨xr,yr⟩ := pair_mem_prod.mp (mem_prod.mpr (s.1 _ k))
  refine ⟨(meets_iff d.space d.digits d.rm).mpr (chain ((meets_iff d.space d.digits d.rm).mp p.1) (Routes.edge xr yr k)),?_⟩
  intro a az h
  apply p.2 _ az
  exact (meets_iff d.space d.digits d.rm).mpr (chain ((meets_iff d.space d.digits d.rm).mp h)
    (Routes.edge yr xr (((s.2 _ xr).2 _ yr).mp k)))
end MixedBV.Ground.Relative.Native.Signed.Fusion.Rooting
end
