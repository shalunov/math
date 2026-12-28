import IU1772WidthsSize
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Widths
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

def view (x y : ZFSet.{u}) (φ : Four.{u}) :=
  Field x fun _ q => Field q fun c h => Field y fun p _ => Field p (φ c h)
def sees (x y : ZFSet.{u}) := view x y fun _ h _ p => p ∈ h
def allows (r F x y : ZFSet.{u}) := view x y fun c _ a _ => ∃ m ∈ r, pair c m ∈ F ∧ a ∈ m
def edges (r F X : ZFSet.{u}) := pairSep (fun x y =>
  x ≠ y ∧ allows r F x y ∧ allows r F y x ∧ (sees x y ∨ sees y x)) X X

variable {a' p' c' h' : ZFSet.{u}}
theorem view_pack {φ : Four.{u}} :
    view (pack a p c h) (pack a' p' c' h') φ ↔ φ c h a' p' :=
  field_pair.trans (field_pair.trans (field_pair.trans field_pair))

theorem sees_pack : sees (pack a p c h) (pack a' p' c' h') ↔ p' ∈ h := view_pack

theorem allows_pack : allows r F (pack a p c h) (pack a' p' c' h') ↔
    ∃ m ∈ r, pair c m ∈ F ∧ a' ∈ m := view_pack

variable {α : Type (u+1)} {ctx : Env N α} {d l m' s : α → ZFSet.{u}}

def viewTest (W : Space N) (x : Slot ctx d) (y : Slot ctx l) (φ : α → Four.{u})
    (r : Test ctx.more.more.more.more.more.more.more.more (fun z =>
      φ z.2.2.2.2.2.2.2.2 z.2.2.2.2.2.1 z.2.2.2.2.1 z.2.1 z.1)) :
    Test ctx (fun i => view (d i) (l i) (φ i)) := by
  have tr : Transitive N := fun _ k _ w => W.down k w
  exact fieldTest tr x (fun i _ q => Field q fun c h => Field (l i) fun p _ => Field p (φ i c h))
    (fieldTest tr Slot.new (fun (i : ZFSet.{u} × ZFSet.{u} × α) c h => Field (l i.2.2) fun p _ => Field p (φ i.2.2 c h))
      (fieldTest tr y.up.up.up.up (fun (i : ZFSet.{u} × ZFSet.{u} × ZFSet.{u} × ZFSet.{u} × α) p _ => Field p (φ i.2.2.2.2 i.2.1 i.1))
        (fieldTest tr Slot.new.up (fun (i : ZFSet.{u} × ZFSet.{u} × ZFSet.{u} × ZFSet.{u} × ZFSet.{u} × ZFSet.{u} × α) => φ i.2.2.2.2.2.2 i.2.2.2.1 i.2.2.1) r)))

def seesTest (W : Space N) (x : Slot ctx d) (y : Slot ctx l) : Test ctx (fun i => sees (d i) (l i)) :=
  viewTest W x y (fun _ _ h _ p => p ∈ h) (Test.mem Slot.new Slot.new.up.up.up.up)

def allowsTest (W : Space N) (r : Slot ctx m') (f : Slot ctx s) (x : Slot ctx d) (y : Slot ctx l) :
    Test ctx (fun i => allows (m' i) (s i) (d i) (l i)) :=
  viewTest W x y (fun i c _ a _ => ∃ v ∈ m' i, pair c v ∈ s i ∧ a ∈ v)
    (Test.someIn W r.up.up.up.up.up.up.up.up
      ((Test.edge W Slot.new.up.up.up.up.up.up Slot.new f.up.up.up.up.up.up.up.up.up).and
        (Test.mem Slot.new.up.up Slot.new)))

theorem edges_mem (W : Space N) (rm : r ∈ N) (fm : F ∈ N) (xm : X ∈ N) : edges r F X ∈ N := by
  let v := two rm fm
  exact relation W xm xm v _
    ((Test.eq Slot.new.up Slot.new).not.and
      ((allowsTest W (parameter v 0).up.up (parameter v 1).up.up Slot.new.up Slot.new).and
        ((allowsTest W (parameter v 0).up.up (parameter v 1).up.up Slot.new Slot.new.up).and
          ((seesTest W Slot.new.up Slot.new).or (seesTest W Slot.new Slot.new.up)))))

theorem edges_simple : Simple X (edges r F X) := by
  refine ⟨fun _ k => mem_prod.mp (rel_sub k),?_⟩
  intro x hx
  refine ⟨fun k => (rel_pair.mp k).2.2.1 rfl,?_⟩
  intro y hy
  rw [edges,rel_pair,rel_pair]
  exact ⟨fun ⟨_,_,n,a,b,u⟩ => ⟨hy,hx,Ne.symm n,b,a,u.symm⟩,
    fun ⟨_,_,n,a,b,u⟩ => ⟨hx,hy,Ne.symm n,b,a,u.symm⟩⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Widths
end
