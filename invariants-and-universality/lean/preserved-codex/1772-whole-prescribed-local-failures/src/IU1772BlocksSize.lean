import IU1772BlocksDistance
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


abbrev arena (r C F : ZFSet.{u}) := twins (nodes r C F)
abbrev ties (r C F A : ZFSet.{u}) := doubled (nodes r C F) (link r C F A)
abbrev peg (i C c : ZFSet.{u}) := pair i (pair C c)
abbrev chip (i c x : ZFSet.{u}) := pair i (pair c x)

variable (d : Challenges N r O C F H A)
include d

theorem bm : bits ∈ N := d.space.down d.om (d.digits.mem 2)
theorem arena_mem : arena r C F ∈ N := d.space.prod (bm d) (nm d)
theorem ties_mem : ties r C F A ∈ N := doubled_mem d.space (bm d) (nm d) (lm d)
theorem ties_simple : Simple (arena r C F) (ties r C F A) := twice (fun _ _ => reverse_link d)
theorem peg_mem (hi : i ∈ bits) (hc : c ∈ C) : peg i C c ∈ arena r C F :=
  pair_mem_prod.mpr ⟨hi,tip_node d hc⟩
theorem chip_mem (hi : i ∈ bits) (p : pair c b ∈ F) (h : x ∈ b) : chip i c x ∈ arena r C F :=
  pair_mem_prod.mpr ⟨hi,cell d p h⟩

theorem count : EqualSize N (arena r C F) r := by
  have W := d.space
  have nb : Fits N r (nodes r C F) := ⟨nm d,restrict_below W (nm d)
    (W.prod d.rm d.rm) d.rm (fun _ h => (mem_sep.mp h).1) d.square⟩
  have br := digits_sub d.digits d.sing.1 (d.digits.mem 2)
  have bb : Fits N r bits := ⟨bm d,identity_below W (bm d) (d.sing.1.1.1.1 _ br)⟩
  have v := two (cm d) (empty_mem W d.rm)
  have m := relation W d.rm (arena_mem d) v (fun x y => ∃ c ∈ C, ∃ p ∈ N,
    p = pair c x ∧ y = pair ∅ p)
    (Test.someIn W (parameter v 0).up.up (Test.ex (Test.and (Test.pairIs W Slot.new.up Slot.new.up.up.up Slot.new) (Test.pairIs W (parameter v 1).up.up.up.up Slot.new Slot.new.up.up))))
  refine bernstein W (arena_mem d) d.rm (bb.prod W d.rm d.square nb).2
    (thin_relation W d.rm (d.ac _ (arena_mem d)) m ?_ ?_)
  · intro x hx
    obtain ⟨c,hc,b,_,p,h⟩ := d.high _ hx
    have a := chip_mem d b0 p h
    exact ⟨_,a,rel_pair.mpr ⟨hx,a,_,hc,_,W.down (nm d) (cell d p h),rfl,rfl⟩⟩
  intro x y z l k
  obtain ⟨_,_,i,_,_,_,rfl,rfl⟩ := rel_pair.mp l
  obtain ⟨_,_,j,_,_,_,rfl,e⟩ := rel_pair.mp k
  exact (pair_inj.mp (pair_inj.mp e).2).2

theorem bound (hi : i ∈ bits) (p : pair c b ∈ F) (q : Place C c b x)
    (hx : x ∈ nodes r C F) : Below N (payload (arena r C F) (ties r C F A) (pair i x)) b := by
  have W := d.space
  have br := (pair_mem_prod.mp (d.fn.1 p)).2
  have m := W.down d.rm br
  have ib := (d.size _ _ p).2.1
  have bt := digits_sub d.digits ib (d.digits.mem 2)
  have bb : Fits N b bits := ⟨bm d,identity_below W (bm d) (ib.1.1.1 _ bt)⟩
  have sq := d.sq _ br ib
  have k := bb.prod W m sq (show Fits N b (prod b b) from ⟨W.prod m m,sq⟩)
  refine restrict_below W (payload_mem' W (arena_mem d) (ties_mem d)
    (W.down (arena_mem d) (pair_mem_prod.mpr ⟨hi,hx⟩))) k.1 m ?_ k.2
  intro y h
  obtain ⟨u,l⟩ := payload_iff.mp h
  obtain ⟨j,hj,z,_,rfl⟩ := mem_prod.mp u
  exact pair_mem_prod.mpr ⟨hj,link_bound d p q (doubled_pair.mp l).2.2.2⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Blocks
end
