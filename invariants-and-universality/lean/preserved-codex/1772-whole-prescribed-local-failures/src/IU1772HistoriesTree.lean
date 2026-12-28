import IU1772WalkMarksWorld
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
def Tree (r Y : ZFSet.{u}) := pairSep (fun i s => Sub s i) r Y
def arrow (a b : ZFSet.{u}) := Field a fun i _ => Field b fun _ s => i ∈ s
def join (X : ZFSet.{u}) := pairSep (fun x y => arrow x y ∨ arrow y x) X X

theorem tree_mem (W : Space N) (rm : r ∈ N) (ym : Y ∈ N) : Tree r Y ∈ N := by
  exact relation W rm ym (two rm ym) _ (Test.every W Slot.new
    (Test.mem Slot.new Slot.new.up.up))

theorem tree_pair (ot : OrdinalSet r) (py : Pow N r Y) :
    pair i s ∈ Tree r Y ↔ i ∈ r ∧ s ∈ N ∧ s ⊆ i := by
  constructor
  · intro h
    obtain ⟨k,y,z⟩ := rel_pair.mp h
    exact ⟨k,((py.2 _).mp y).1,fun _ l => z _ l⟩
  rintro ⟨k,m,u⟩
  exact rel_pair.mpr ⟨k,(py.2 _).mpr ⟨m,fun _ l => ot.1 _ k _ (u l)⟩,fun _ l => u l⟩

theorem arrow_pair : arrow (pair i x) (pair j y) ↔ i ∈ y := field_pair.trans field_pair

def arrowTest {α : Type (u+1)} {ctx : Env N α} {d l : α → ZFSet.{u}} (W : Space N)
    (x : Slot ctx d) (y : Slot ctx l) : Test ctx (fun q => arrow (d q) (l q)) := by
  have tr : Transitive N := fun _ k _ w => W.down k w
  exact fieldTest tr x (fun q i _ => Field (l q) fun _ s => i ∈ s)
    (fieldTest tr y.up.up (fun (q : ZFSet.{u} × ZFSet.{u} × α) _ s => q.2.1 ∈ s)
      (Test.mem Slot.new.up.up.up Slot.new))

theorem join_mem (W : Space N) (xm : X ∈ N) : join X ∈ N :=
  relation W xm xm (two xm xm) _ ((arrowTest W Slot.new.up Slot.new).or
    (arrowTest W Slot.new Slot.new.up))

theorem simple_tree : Simple (Tree r Y) (join (Tree r Y)) := by
  refine ⟨fun _ k => mem_prod.mp (rel_sub k),?_⟩
  intro x k
  obtain ⟨i,_,s,_,rfl,u⟩ := mem_pairSep.mp k
  constructor
  · intro m
    have h := (rel_pair.mp m).2.2
    exact mem_irrefl _ (u _ (arrow_pair.mp (h.elim id id)))
  intro y l
  rw [join,rel_pair,rel_pair]
  exact ⟨fun p => ⟨l,k,p.2.2.symm⟩,fun p => ⟨k,l,p.2.2.symm⟩⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Histories
end
