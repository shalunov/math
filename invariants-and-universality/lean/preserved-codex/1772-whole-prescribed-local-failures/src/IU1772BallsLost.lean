import IU1772BallsRead
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Balls
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed Fusion.Diameters
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}


def Lost (N r H b D : ZFSet.{u}) :=
  Simple b D ∧ ∃ X ∈ N, ∃ Y ∈ N, ∃ A ∈ N, ∃ U ∈ N, ∃ V ∈ N,
    Sweep N r H b b X ∧ Sweep N r H b X Y ∧ Sweep N r H b Y A ∧ Final N A H U V ∧
    ¬ ∃ g ∈ N, Relative.Induced N b D U V g

variable {α : Type (u+1)} {ctx : Env N α} {r' h' b' d' : α → ZFSet.{u}}

def lostTest (W : Space N) (r : Slot ctx r') (H : Slot ctx h') (b : Slot ctx b') (D : Slot ctx d') :
    Test ctx (fun i => Lost N (r' i) (h' i) (b' i) (d' i)) :=
  (Test.and (Test.Simple W b D) (Test.ex (Test.ex (Test.ex (Test.ex (Test.ex (Test.and (sweepTest W r.up.up.up.up.up H.up.up.up.up.up b.up.up.up.up.up b.up.up.up.up.up Slot.new.up.up.up.up) (Test.and (sweepTest W r.up.up.up.up.up H.up.up.up.up.up b.up.up.up.up.up Slot.new.up.up.up.up Slot.new.up.up.up) (Test.and (sweepTest W r.up.up.up.up.up H.up.up.up.up.up b.up.up.up.up.up Slot.new.up.up.up Slot.new.up.up) (Test.and (finalTest W Slot.new.up.up H.up.up.up.up.up Slot.new.up Slot.new) (Test.not (Test.ex (Test.Induced W b.up.up.up.up.up.up D.up.up.up.up.up.up Slot.new.up.up Slot.new.up Slot.new)))))))))))))

theorem lost_read (W : Space N) (l : Lost N r H b D) :
    ¬∃ g ∈ N, Relative.Induced N b D (prod (ball N r H b) (ball N r H b))
      (decode (ball N r H b) H) g := by
  obtain ⟨_,X,_,Y,_,A,am,U,um,V,_,x,y,z,w,no⟩ := l
  obtain ⟨rfl,rfl⟩ := (final_iff W am um).mp w
  rw [sweep_iff.mp z,sweep_iff.mp y,sweep_iff.mp x] at no
  exact no

theorem missed (d : LimitBase N r O) (sq : Squares N r) (hm : H ∈ N)
    (br : b ∈ r) (ib : Infinite N b) (fail : ¬∃ V ∈ N, Universal N b V) :
    ∃ D ∈ N, Lost N r H b D := by
  have W := d.space
  have bm := W.down d.rm br
  have a := ball_fits d sq hm br ib
  have h := a.prod W bm (sq _ br ib) a
  have m := decode_mem W a.1 hm
  obtain ⟨p,pm,i⟩ := h.2
  have k := pad_mem W h.1 m bm pm
  have bad := fail ∘ (fun u => Exists.intro _ (And.intro k u))
  have ex : ∃ D ∈ N, Simple b D ∧ ¬ ∃ f ∈ N, Relative.Induced N b D
      (prod (ball N r H b) (ball N r H b)) (decode (ball N r H b) H) f := by
    by_contra! no
    apply bad
    refine ⟨pad_simple decode_simple i,?_⟩
    intro D dm s
    obtain ⟨f,fm,l⟩ := no D dm s
    exact Localmin.trans W bm h.1 bm fm pm l (pad_induced i)
  obtain ⟨D,dm,sd,no⟩ := ex
  have l := lanes_mem W d.rm hm bm
  have x := collect_mem W d.rm bm l
  have y := collect_mem W d.rm x l
  exact ⟨_,dm,sd,_,x,_,y,_,a.1,_,h.1,_,m,sweep_iff.mpr rfl,sweep_iff.mpr rfl,
    sweep_iff.mpr rfl,(final_iff W a.1 h.1).mpr ⟨rfl,rfl⟩,no⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Balls
end
