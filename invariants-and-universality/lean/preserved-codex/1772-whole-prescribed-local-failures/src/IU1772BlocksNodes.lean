import IU1772BallsProduct
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Blocks
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed Fusion.Diameters Fusion.Balls
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}


def nodes (r C F : ZFSet.{u}) :=
  ZFSet.sep (fun x => Tip C x ∨ ∃ c ∈ C, ∃ b ∈ r, pair c b ∈ F ∧ x ∈ slice c b) (prod r r)

theorem nodes_mem (W : Space N) (rm : r ∈ N) (cm : C ∈ N) (fm : F ∈ N) :
    nodes r C F ∈ N := by
  have v := (two cm fm).cons rm
  have s := sep_mem W (W.prod rm rm) v
    (fun x => Tip C x ∨ ∃ c ∈ C, ∃ b ∈ r, pair c b ∈ F ∧ ∃ j ∈ b, x = pair c j)
    (Test.or (Test.someIn W (parameter v 1) (Test.pairIs W (parameter v 1).up Slot.new input.up)) (Test.someIn W (parameter v 1) (Test.someIn W (parameter v 0).up (Test.and (Test.edge W Slot.new.up Slot.new (parameter v 2).up.up) (Test.someIn W Slot.new (Test.pairIs W Slot.new.up.up Slot.new input.up.up.up))))))
  simpa only [nodes,slice_iff] using s

def Beam (r C F x y : ZFSet.{u}) :=
  ∃ c ∈ C, ∃ b ∈ r, pair c b ∈ F ∧ x = pair C c ∧ y ∈ prod b b

def DataEdge (C A x y : ZFSet.{u}) :=
  ∃ c ∈ C, ∃ D, pair c D ∈ A ∧ ∃ i j, x = pair c i ∧ y = pair c j ∧ pair i j ∈ D

def link (r C F A : ZFSet.{u}) :=
  pairSep (fun x y => Beam r C F x y ∨ Beam r C F y x ∨ DataEdge C A x y)
    (nodes r C F) (nodes r C F)

variable {α : Type (u+1)} {ctx : Env N α} {r' C' F' A' x' y' : α → ZFSet.{u}}

def beamTest (W : Space N) (r : Slot ctx r') (C : Slot ctx C') (F : Slot ctx F')
    (x : Slot ctx x') (y : Slot ctx y') : Test ctx (fun v => Beam (r' v) (C' v) (F' v) (x' v) (y' v)) :=
  (Test.someIn W C (Test.someIn W r.up (Test.and (Test.edge W Slot.new.up Slot.new F.up.up) (Test.and (Test.pairIs W C.up.up Slot.new.up x.up.up) (Test.prod W Slot.new Slot.new y.up.up)))))

def dataTest (W : Space N) (C : Slot ctx C') (A : Slot ctx A')
    (x : Slot ctx x') (y : Slot ctx y') :
    Test ctx (fun v => DataEdge (C' v) (A' v) (x' v) (y' v)) := by
  have tr : Transitive N := fun _ h _ k => W.down h k
  apply (Test.someIn W C (Test.ex (Test.and (Test.edge W Slot.new.up Slot.new A.up.up) (Test.ex (Test.ex (Test.and (Test.pairIs W Slot.new.up.up.up Slot.new.up x.up.up.up.up) (Test.and (Test.pairIs W Slot.new.up.up.up Slot.new y.up.up.up.up) (Test.edge W Slot.new.up Slot.new Slot.new.up.up)))))))).iff_of
  intro v hv
  constructor
  · rintro ⟨c,hc,D,_,p,i,_,j,_,q,s,t⟩
    exact ⟨_,hc,_,p,i,j,q,s,t⟩
  rintro ⟨c,hc,D,p,i,j,q,s,t⟩
  have m := (field_mem tr (W.down (A.2 _ hv).2 p)).2
  have h := field_mem tr (W.down m t)
  exact ⟨_,hc,_,m,p,_,h.1,_,h.2,q,s,t⟩

theorem link_mem (W : Space N) (rm : r ∈ N) (cm : C ∈ N) (fm : F ∈ N) (am : A ∈ N) :
    link r C F A ∈ N := by
  have v := ((two fm am).cons cm).cons rm
  have m := nodes_mem W rm cm fm
  exact relation W m m v _
    (Test.or (beamTest W (parameter v 0).up.up (parameter v 1).up.up (parameter v 2).up.up Slot.new.up Slot.new) (Test.or (beamTest W (parameter v 0).up.up (parameter v 1).up.up (parameter v 2).up.up Slot.new Slot.new.up) (dataTest W (parameter v 1).up.up (parameter v 3).up.up Slot.new.up Slot.new)))
end MixedBV.Ground.Relative.Native.Signed.Fusion.Blocks
end
