import IU1772HistoriesTree
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Histories
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
def Row (D i a : ZFSet.{u}) :=
  Sub a i ∧ ∀ j ∈ i, j ∈ a ↔ pair i j ∈ D

def listing (r Y D : ZFSet.{u}) :=
  pairSep (fun i a => Field a fun j s => j = i ∧ Row D i s) r (Tree r Y)

theorem listing_pair : pair i (pair j s) ∈ listing r Y D ↔
    i ∈ r ∧ pair j s ∈ Tree r Y ∧ j = i ∧ Row D i s :=
  rel_pair.trans (and_congr_right fun _ => and_congr_right fun _ => field_pair)

theorem list_mem (W : Space N) (rm : r ∈ N) (ym : Y ∈ N) (dm : D ∈ N) : listing r Y D ∈ N := by
  have v := two dm rm
  exact relation W rm (tree_mem W rm ym) v _
    (fieldTest (fun _ h _ k => W.down h k) Slot.new
      (fun (q : ZFSet.{u} × ZFSet.{u} × ZFSet.{u}) j s => j = q.2.1 ∧ Row D q.2.1 s)
      ((Test.eq Slot.new.up Slot.new.up.up.up).and
        ((Test.every W Slot.new (Test.mem Slot.new Slot.new.up.up.up.up)).and
          (Test.every W Slot.new.up.up.up ((Test.mem Slot.new Slot.new.up).iff
            (Test.edge W Slot.new.up.up.up.up Slot.new (parameter v 0).up.up.up.up.up))))))

theorem row_code (W : Space N) (rm : r ∈ N) (dm : D ∈ N) (k : i ∈ r) :
    ∃ a ∈ N, Row D i a := by
  have im := W.down rm k
  have u := two im dm
  let x := ZFSet.sep (fun j => pair i j ∈ D) i
  have xm : x ∈ N := sep_mem W im u _ (Test.edge W (parameter u 0) input (parameter u 1))
  exact ⟨_,xm,fun _ h => (mem_sep.mp h).1,fun _ l => mem_sep.trans (and_iff_right l)⟩

theorem list_code (W : Space N) (rm : r ∈ N) (ot : OrdinalSet r) (py : Pow N r Y)
    (dm : D ∈ N) : Injects r (Tree r Y) (listing r Y D) := by
  refine ⟨⟨rel_sub,?_⟩,?_⟩
  · intro i k
    obtain ⟨x,xm,u⟩ := row_code W rm dm k
    have v := (tree_pair ot py).mpr ⟨k,xm,fun _ h => u.1 _ h⟩
    refine ⟨_,listing_pair.mpr ⟨k,v,rfl,u⟩,?_⟩
    intro a m
    obtain ⟨_,_,j,y,rfl,rfl,h⟩ := rel_pair.mp m
    have e : y = x := ZFSet.ext fun z => ⟨fun l =>
      (u.2 _ (h.1 _ l)).mpr ((h.2 _ (h.1 _ l)).mp l),fun l =>
      (h.2 _ (u.1 _ l)).mpr ((u.2 _ (u.1 _ l)).mp l)⟩
    rw [e]
  intro i j a l m
  obtain ⟨_,_,k,y,rfl,rfl,_⟩ := rel_pair.mp l
  exact (listing_pair.mp m).2.2.1

theorem list_induced (W : Space N) (rm : r ∈ N) (ot : OrdinalSet r) (py : Pow N r Y)
    (dm : D ∈ N) (s : Simple r D) :
    Relative.Induced N r D (Tree r Y) (join (Tree r Y)) (listing r Y D) := by
  refine ⟨list_code W rm ot py dm,?_⟩
  intro i ir j jr x xt y yt m k
  obtain ⟨_,_,_,a,rfl,rfl,u⟩ := rel_pair.mp m
  obtain ⟨_,_,_,b,rfl,rfl,v⟩ := rel_pair.mp k
  constructor
  · intro e
    refine rel_pair.mpr ⟨xt,yt,?_⟩
    rcases ot.2.2 _ ir _ jr with l|l|l
    · exact .inl (arrow_pair.mpr ((v.2 _ l).mpr (((s.2 _ ir).2 _ jr).mp e)))
    · exact ((s.2 _ ir).1 (l.symm ▸ e)).elim
    exact .inr (arrow_pair.mpr ((u.2 _ l).mpr e))
  intro h
  rcases (rel_pair.mp h).2.2 with a|b
  · have l := arrow_pair.mp a
    exact ((s.2 _ ir).2 _ jr).mpr ((v.2 _ (v.1 _ l)).mp l)
  have l := arrow_pair.mp b
  exact (u.2 _ (u.1 _ l)).mp l
end MixedBV.Ground.Relative.Native.Signed.Fusion.Histories
end
