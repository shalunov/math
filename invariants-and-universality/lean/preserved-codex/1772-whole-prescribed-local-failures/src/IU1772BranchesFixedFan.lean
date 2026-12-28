import IU1772BranchesFixedTrace
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.BranchesFixed
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}


def Tip (C x : ZFSet.{u}) := ∃ c ∈ C, x = pair C c
def ray (C R x y : ZFSet.{u}) := ∃ c ∈ C, x = pair C c ∧ pair c y ∈ R
def fan (X C R : ZFSet.{u}) := pairSep (fun x y => ray C R x y ∨ ray C R y x) X X

structure Layout (X C R : ZFSet.{u}) : Prop where
  tip : ∀ c ∈ C, pair C c ∈ X
  side : ∀ c ∈ C, ∀ x, pair c x ∈ R → x ∈ X ∧ ¬ Tip C x

theorem fan_mem (W : Space N) (xm : X ∈ N) (cm : C ∈ N) (rm : R ∈ N) :
    fan X C R ∈ N := by
  have v := two cm rm
  exact relation W xm xm v _
    (Test.or (Test.someIn W (parameter v 0).up.up (Test.and (Test.pairIs W (parameter v 0).up.up.up Slot.new Slot.new.up.up) (Test.edge W Slot.new Slot.new.up (parameter v 1).up.up.up))) (Test.someIn W (parameter v 0).up.up (Test.and (Test.pairIs W (parameter v 0).up.up.up Slot.new Slot.new.up) (Test.edge W Slot.new Slot.new.up.up (parameter v 1).up.up.up))))

theorem fan_simple (l : Layout X C R) : Simple X (fan X C R) := by
  refine ⟨fun _ h => mem_prod.mp (rel_sub h),?_⟩
  intro x hx
  have no : ¬ray C R x x := by
    rintro ⟨c,h,e,k⟩
    exact (l.side _ h _ k).2 ⟨_,h,e⟩
  refine ⟨fun e => ((rel_pair.mp e).2.2).elim no no,?_⟩
  intro y hy
  exact ⟨fun e => rel_pair.mpr ⟨hy,hx,(rel_pair.mp e).2.2.symm⟩,
    fun e => rel_pair.mpr ⟨hx,hy,(rel_pair.mp e).2.2.symm⟩⟩

theorem fan_edge (l : Layout X C R) (hc : c ∈ C) :
    pair (pair C c) x ∈ fan X C R ↔ pair c x ∈ R := by
  constructor
  · intro k
    rcases (rel_pair.mp k).2.2 with ⟨i,_,e,q⟩|⟨i,h,_,q⟩
    · exact (pair_inj.mp e).2.symm ▸ q
    exact ((l.side _ h _ q).2 ⟨_,hc,rfl⟩).elim
  exact fun k => rel_pair.mpr ⟨l.tip _ hc,(l.side _ hc _ k).1,.inl ⟨_,hc,rfl,k⟩⟩

theorem leaf_edge (l : Layout X C R) (a : ¬ Tip C x) :
    pair x y ∈ fan X C R ↔ ∃ c ∈ C, y = pair C c ∧ pair c x ∈ R := by
  constructor
  · intro k
    rcases (rel_pair.mp k).2.2 with ⟨i,h,e,_⟩|p
    · exact (a ⟨i,h,e⟩).elim
    exact p
  rintro ⟨c,hc,rfl,k⟩
  exact rel_pair.mpr ⟨(l.side _ hc _ k).1,l.tip _ hc,.inr ⟨_,hc,rfl,k⟩⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.BranchesFixed
end
