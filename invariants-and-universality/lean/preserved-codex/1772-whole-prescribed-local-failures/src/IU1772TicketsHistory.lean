import IU1772TicketsGuard
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Tickets
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}


def Seen (r X D Z x q : ZFSet.{u}) := ∃ y ∈ X, ∃ b ∈ r, pair x y ∈ D ∧ pair y (pair b q) ∈ Z

def Match (N r X D Z J x w : ZFSet.{u}) :=
  ReadRows N w fun a p c h => pair x (pair a p) ∈ Z ∧ pair x c ∈ J ∧
    ∀ q ∈ N, q ∈ h ↔ q ∈ prod a a ∧ Seen r X D Z x q

theorem match_mem (d : Tagged N r O X D f g Z) (jm : J ∈ N) (ym : Y ∈ N) :
    pairSep (Match N r X D Z J) X Y ∈ N := by
  have W := d.space
  have v := (((two d.zm jm).cons d.dm).cons d.xm).cons d.rm
  refine relation W d.xm ym v _ ?_
  refine rowsTest W Slot.new (fun (i : ZFSet.{u} × ZFSet.{u} × ZFSet.{u}) a p c h =>
    pair i.2.1 (pair a p) ∈ Z ∧ pair i.2.1 c ∈ J ∧
      ∀ q ∈ N, q ∈ h ↔ q ∈ prod a a ∧ Seen r X D Z i.2.1 q) ?_
  exact (Test.and (markTest W Slot.new.up.up.up.up.up Slot.new.up.up.up Slot.new.up.up (parameter v 3).up.up.up.up.up.up) (Test.and (Test.edge W Slot.new.up.up.up.up.up Slot.new.up (parameter v 4).up.up.up.up.up.up) (Test.all (Test.iff (Test.mem Slot.new Slot.new.up) (Test.and (Test.prod W Slot.new.up.up.up.up Slot.new.up.up.up.up Slot.new) (Test.someIn W (parameter v 1).up.up.up.up.up.up.up (Test.someIn W (parameter v 0).up.up.up.up.up.up.up.up (Test.and (Test.edge W Slot.new.up.up.up.up.up.up.up.up Slot.new.up (parameter v 2).up.up.up.up.up.up.up.up.up) (markTest W Slot.new.up Slot.new Slot.new.up.up (parameter v 3).up.up.up.up.up.up.up.up.up)))))))))

theorem seen_mem (d : Tagged N r O X D f g Z) (hx : x ∈ X) (ar : a ∈ r) :
    ZFSet.sep (Seen r X D Z x) (prod a a) ∈ N := by
  have W := d.space
  have am := W.down d.rm ar
  have v := (((two d.zm (W.down d.xm hx)).cons d.dm).cons d.xm).cons d.rm
  exact sep_mem W (W.prod am am) v _
    (Test.someIn W (parameter v 1) (Test.someIn W (parameter v 0).up (Test.and (Test.edge W (parameter v 4).up.up Slot.new.up (parameter v 2).up.up) (markTest W Slot.new.up Slot.new input.up.up (parameter v 3).up.up))))

theorem mapped (d : Tagged N r O X D f g Z) (cr : C ∈ r) (py : Pow N (prod r r) Y)
    (jm : J ∈ N) (fn : IsFunc X C J) :
    ∃ E ∈ N, IsFunc X (labels N r C Y) E ∧ ∀ x w, pair x w ∈ E → Match N r X D Z J x w := by
  have W := d.space
  have cm := W.down d.rm cr
  have lm := labels_mem W d.rm cm py.1
  refine internal_choice W d.ac d.xm lm (match_mem d jm lm) ?_
  intro x hx
  obtain ⟨w,t,_⟩ := d.zf.2 x hx
  obtain ⟨a,ar,p,_,rfl⟩ := mem_prod.mp (pair_mem_prod.mp (d.zf.1 t)).2
  have pa := avail_pair (field_pair.mp (d.zt x _ t)).1
  obtain ⟨c,e,_⟩ := fn.2 x hx
  have ck := (pair_mem_prod.mp (fn.1 e)).2
  have am := W.down d.rm ar
  have hm := seen_mem d hx ar
  exact ⟨_,(labels_iff W d.rm d.sing.1.1.1 cm py).mpr
    ⟨_,ar,_,pa,_,ck,_,hm,fun _ l => (mem_sep.mp l).1,rfl⟩,
    rows_iff.mpr ⟨am,W.down (W.prod am am) pa,W.down cm ck,hm,t,e,fun _ _ => mem_sep⟩⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Tickets
end
