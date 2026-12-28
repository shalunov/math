import IU1772DiametersProduct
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


def lanes (N r H b : ZFSet.{u}) :=
  pairSep (fun x y => Light N r H b x ∧ (x = y ∨ pair x y ∈ H)) r r

def ball (N r H b : ZFSet.{u}) :=
  let K := lanes N r H b
  collect r (collect r (collect r b K) K) K

theorem lanes_mem (W : Space N) (rm : r ∈ N) (hm : H ∈ N) (bm : b ∈ N) :
    lanes N r H b ∈ N := by
  have v := (two hm bm).cons rm
  exact relation W rm rm v _
    (Test.and (lightTest W (parameter v 0).up.up (parameter v 1).up.up (parameter v 2).up.up Slot.new.up) (Test.or (Test.eq Slot.new.up Slot.new) (Test.edge W Slot.new.up Slot.new (parameter v 1).up.up)))

theorem lanes_below (d : LimitBase N r O) (hm : H ∈ N) (br : b ∈ r)
    (ib : Infinite N b) (xr : x ∈ r) : Below N (payload r (lanes N r H b) x) b := by
  have W := d.space
  have bm := W.down d.rm br
  have xm := W.down d.rm xr
  have pm := payload_mem' W d.rm (lanes_mem W d.rm hm bm) xm
  by_cases l : Light N r H b x
  · obtain ⟨B,m,n,i⟩ := l
    refine restrict_below W pm (insert_mem W xm m) bm ?_
      (below_insert W d.om d.digits (d.ac _ bm) (digits_sub d.digits ib) m i xm)
    intro y h
    obtain ⟨_,yr,_,k⟩ := rel_pair.mp (payload_iff.mp h).2
    exact mem_insert_iff.mpr (k.imp Eq.symm (n.2 _ yr).mpr)
  exact identity_below W pm (fun _ h => (l (rel_pair.mp (payload_iff.mp h).2).2.2.1).elim)

theorem ball_fits (d : LimitBase N r O) (sq : Squares N r) (hm : H ∈ N)
    (br : b ∈ r) (ib : Infinite N b) : Fits N b (ball N r H b) := by
  have W := d.space
  have bm := W.down d.rm br
  have lm := lanes_mem W d.rm hm bm
  have step {A} (p : Fits N b A) (a : A ⊆ r) : Fits N b (collect r A (lanes N r H b)) :=
    ⟨collect_mem W d.rm p.1 lm,Regions.combine W d.ac bm (sq b br ib) p.1 p.2 d.rm lm
      (fun _ h => lanes_below d hm br ib (a h))⟩
  have first := step (A := b) ⟨bm,identity_below W bm (fun _ h => h)⟩ (d.sing.1.1.1.1 _ br)
  have two := step first (fun _ h => (collect_iff.mp h).1)
  exact step two (fun _ h => (collect_iff.mp h).1)

theorem reach (xb : x ∈ b) (xy : pair x y ∈ lanes N r H b) (yz : pair y z ∈ lanes N r H b)
    (zw : pair z w ∈ lanes N r H b) : w ∈ ball N r H b :=
  collect_iff.mpr ⟨(rel_pair.mp zw).2.1,_,collect_iff.mpr ⟨(rel_pair.mp yz).2.1,_,
    collect_iff.mpr ⟨(rel_pair.mp xy).2.1,_,xb,xy⟩,yz⟩,zw⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Balls
end
