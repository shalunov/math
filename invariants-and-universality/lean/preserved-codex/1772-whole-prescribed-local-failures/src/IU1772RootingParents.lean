import IU1772RootingLevel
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


def Back (O D F x y : ZFSet.{u}) :=
  (pair x ∅ ∈ F ∧ x = y) ∨ (pair x y ∈ D ∧ ∃ i ∈ O, ∃ j ∈ O, pair x j ∈ F ∧ pair y i ∈ F ∧ Step i j)

structure Parents (N r O D F P : ZFSet.{u}) : Prop extends Depth N r O D F where
  pm : P ∈ N
  pf : IsFunc r r P
  back : ∀ x y, pair x y ∈ P → Back O D F x y

theorem parents (d : Depth N r O D F) : ∃ P, Parents N r O D F P := by
  have W := d.space
  have v := ((two d.fm (empty_mem W d.rm)).cons d.dm).cons d.om
  have m : pairSep (Back O D F) r r ∈ N := relation W d.rm d.rm v _
    (Test.or (Test.and (Test.edge W Slot.new.up (parameter v 3).up.up (parameter v 2).up.up) (Test.eq Slot.new.up Slot.new)) (Test.and (Test.edge W Slot.new.up Slot.new (parameter v 1).up.up) (Test.someIn W (parameter v 0).up.up (Test.someIn W (parameter v 0).up.up.up (Test.and (Test.edge W Slot.new.up.up.up Slot.new (parameter v 2).up.up.up.up) (Test.and (Test.edge W Slot.new.up.up Slot.new.up (parameter v 2).up.up.up.up) (Test.Step W Slot.new.up Slot.new)))))))
  have all (x) (xr : x ∈ r) : ∃ y ∈ r, Back O D F x y := by
    obtain ⟨i,e,_⟩ := d.fn.2 x xr
    obtain ⟨n,rfl⟩ := (d.digits.2 _).mp (pair_mem_prod.mp (d.fn.1 e)).2
    cases n with
    | zero => exact ⟨_,xr,.inl ⟨e,rfl⟩⟩
    | succ n =>
      obtain ⟨y,yr,k,g⟩ := move_down d e
      exact ⟨_,yr,.inr ⟨k,_,d.digits.mem n,_,d.digits.mem (n+1),e,g,num_step n⟩⟩
  obtain ⟨P,pm,pf,b⟩ := internal_choice W d.ac d.rm d.rm m all
  exact ⟨P,d,pm,pf,b⟩

variable {P : ZFSet.{u}} (d : Parents N r O D F P)
include d

theorem back_step {n : Nat} (e : pair x (num (n+1)) ∈ F) (k : pair x y ∈ P) :
    pair x y ∈ D ∧ pair y (num n) ∈ F := by
  rcases d.back x y k with ⟨g,_⟩|⟨a,i,_,j,_,g,h,v⟩
  · exact (notMem_empty _ (single_value d.fn e g ▸ (num_step n).1)).elim
  have w := prev_unique (single_value d.fn g e ▸ v) (num_step n)
  exact ⟨a,w ▸ h⟩

theorem back_zero (e : pair x ∅ ∈ F) (k : pair x y ∈ P) : x = y := by
  rcases d.back x y k with ⟨_,w⟩|⟨_,_,_,_,_,g,_,s⟩
  · exact w
  exact (notMem_empty _ (single_value d.fn g e ▸ s.1)).elim
end MixedBV.Ground.Relative.Native.Signed.Fusion.Rooting
end
