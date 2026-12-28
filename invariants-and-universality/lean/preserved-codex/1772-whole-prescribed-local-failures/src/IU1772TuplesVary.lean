import IU1772TuplesCopies
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Tuples
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

def host (X A t H : ZFSet.{u}) := pairSep
  (fun a b => ∃ p ∈ A, ∃ x ∈ t, ∃ y ∈ t, pair p x ∈ a ∧ pair p y ∈ b ∧ pair x y ∈ H) X X

theorem host_mem (W : Space N) (xm : X ∈ N) (am : A ∈ N) (tm : t ∈ N) (hm : H ∈ N) :
    host X A t H ∈ N := by
  let v := ((two hm tm).cons am)
  exact relation W xm xm v _ (Test.someIn W (parameter v 0).up.up
    (Test.someIn W (parameter v 2).up.up.up
      (Test.someIn W (parameter v 2).up.up.up.up
        ((Test.edge W Slot.new.up.up Slot.new.up Slot.new.up.up.up.up).and
          ((Test.edge W Slot.new.up.up Slot.new Slot.new.up.up.up).and
            (Test.edge W Slot.new.up Slot.new (parameter v 1).up.up.up.up.up))))))

theorem host_simple (seq : Sequences M C t X) (s : Simple t H) :
    Simple X (host X A t H) := by
  refine ⟨fun _ k => mem_prod.mp (rel_sub k),?_⟩
  intro a ha
  constructor
  · intro k
    obtain ⟨_,_,p,_,x,hx,y,_,i,j,h⟩ := rel_pair.mp k
    rw [single_value ((seq.2 _).mp ha).2 j i] at h
    exact (s.2 _ hx).1 h
  intro b hb
  rw [host,rel_pair,rel_pair]
  exact ⟨fun ⟨_,_,p,l,x,u,y,v,i,j,h⟩ => ⟨hb,ha,p,l,y,v,x,u,j,i,((s.2 _ u).2 _ v).mp h⟩,
    fun ⟨_,_,p,l,x,u,y,v,i,j,h⟩ => ⟨ha,hb,p,l,y,v,x,u,j,i,((s.2 _ u).2 _ v).mp h⟩⟩

def line (C t F x : ZFSet.{u}) :=
  pairSep (fun p y => pair (pair p x) y ∈ F) C t

theorem line_mem (W : Space N) (cm : C ∈ N) (tm : t ∈ N) (fm : F ∈ N) (xm : x ∈ N) :
    line C t F x ∈ N := by
  let v := two fm xm
  exact relation W cm tm v _
    (tripleTest W Slot.new.up (parameter v 1).up.up Slot.new (parameter v 0).up.up)

theorem line_fn (fn : IsFunc (prod C t) t F) (hx : x ∈ t) :
    IsFunc C t (line C t F x) := by
  refine ⟨rel_sub,?_⟩
  intro p hp
  obtain ⟨y,k,u⟩ := fn.2 _ (pair_mem_prod.mpr ⟨hp,hx⟩)
  exact ⟨y,rel_pair.mpr ⟨hp,(pair_mem_prod.mp (fn.1 k)).2,k⟩,fun _ l => u _ (rel_pair.mp l).2.2⟩

def tupleMap (t C X F : ZFSet.{u}) := pairSep
  (fun x a => ∀ p ∈ C, ∀ y ∈ t, pair p y ∈ a → pair (pair p x) y ∈ F) t X

theorem map_mem (W : Space N) (cm : C ∈ N) (tm : t ∈ N) (xm : X ∈ N) (fm : F ∈ N) :
    tupleMap t C X F ∈ N := by
  let v := (two fm tm).cons cm
  exact relation W tm xm v _ (Test.every W (parameter v 0).up.up
    (Test.every W (parameter v 2).up.up.up
      ((Test.edge W Slot.new.up Slot.new Slot.new.up.up).imp
        (tripleTest W Slot.new.up Slot.new.up.up.up Slot.new (parameter v 1).up.up.up.up))))
end MixedBV.Ground.Relative.Native.Signed.Fusion.Tuples
end
