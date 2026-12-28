import IU1772PlanMarksGather
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.PlanMarks
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
def Grant (C j x z : ZFSet.{u}) :=
  ∃ a ∈ C, Mark a (pair j (image x z))

def Prior (C t u y : ZFSet.{u}) :=
  Field u fun j b => Field b fun x z => x ∈ t ∧ y ∈ z ∧ Grant C j x y

def incoming (C t f : ZFSet.{u}) := pairSep (Prior C t) f t

theorem prior_iff :
    Prior C t (pair j (image x z)) y ↔ x ∈ t ∧ y ∈ z ∧ Grant C j x y :=
  field_pair.trans field_pair

section
variable {α : Type (u+1)} {ctx : Env N α} {c l m d s : α → ZFSet.{u}} (W : Space N)
include W

def markIn (hp : Slot ctx c) (hj : Slot ctx l) (hx : Slot ctx m) (hz : Slot ctx d) :
    Test ctx (fun w => Mark (c w) (pair (l w) (image (m w) (d w)))) :=
  fieldTest (fun _ h _ k => W.down h k) hp (fun w _ f => pair (l w) (image (m w) (d w)) ∈ f)
    (markTest W hj.up.up hx.up.up hz.up.up Slot.new)

def grantTest (hc : Slot ctx c) (hj : Slot ctx l) (hx : Slot ctx m) (hz : Slot ctx d) :
    Test ctx (fun w => Grant (c w) (l w) (m w) (d w)) :=
  Test.someIn W hc (markIn W Slot.new hj.up hx.up hz.up)

def priorTest (hc : Slot ctx c) (ht : Slot ctx l) (hu : Slot ctx m) (hy : Slot ctx d) :
    Test ctx (fun w => Prior (c w) (l w) (m w) (d w)) := by
  have tr : Transitive N := fun _ h _ k => W.down h k
  exact fieldTest tr hu
    (fun w j b => Field b fun x z => x ∈ l w ∧ d w ∈ z ∧ Grant (c w) j x (d w))
    (fieldTest tr Slot.new (fun (w : ZFSet.{u} × ZFSet.{u} × α) x z =>
      x ∈ l w.2.2 ∧ d w.2.2 ∈ z ∧ Grant (c w.2.2) w.2.1 x (d w.2.2))
      ((Test.mem Slot.new.up ht.up.up.up.up).and ((Test.mem hy.up.up.up.up Slot.new).and
        (grantTest W hc.up.up.up.up Slot.new.up.up.up Slot.new.up hy.up.up.up.up))))
end

theorem incoming_mem (W : Space N) (cm : C ∈ N) (tm : t ∈ N) (fm : f ∈ N) :
    incoming C t f ∈ N := by
  have v := two cm tm
  exact relation W fm tm v _ (priorTest W (parameter v 0).up.up (parameter v 1).up.up
    Slot.new.up Slot.new)
end MixedBV.Ground.Relative.Native.Signed.Fusion.PlanMarks
end
