import IU1772WalkMarksList
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.WalkMarks
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
def Stand (H S Z v b w c p : ZFSet.{u}) :=
  Under p Z ∧ Field p fun r f => Field r fun _ g =>
    Field g fun a E => Past H S Z v b w c a E f

theorem stand_iff : Stand H S Z v b w c (pair (pair p (pair a E)) f) ↔
    Under (pair (pair p (pair a E)) f) Z ∧ Past H S Z v b w c a E f :=
  and_congr_right fun _ => field_pair.trans (field_pair.trans field_pair)

section
variable {α : Type (u+1)} {ctx : Env N α}
  {d₁ d₂ d₃ d₄ d₅ d₆ d₇ d₈ d₉ d₀ : α → ZFSet.{u}}
  (W : Space N)
include W

def faithfulTest (hz : Slot ctx d₁) (hv : Slot ctx d₂) (hb : Slot ctx d₃)
    (ha : Slot ctx d₄) (hc : Slot ctx d₅) :
    Test ctx (fun q => Faithful (d₁ q) (d₂ q) (d₃ q) (d₄ q) (d₅ q)) :=
  (Test.every W hv ((Test.mem Slot.new hz.up).imp (Test.mem Slot.new ha.up))).and
    (Test.every W hv ((Test.mem Slot.new hz.up).imp (Test.every W hv.up
      ((Test.mem Slot.new hz.up.up).imp
        ((Test.edge W Slot.new.up Slot.new hc.up.up).iff
          (Test.edge W Slot.new.up Slot.new hb.up.up))))))

def oldTest (hh : Slot ctx d₁) (hz : Slot ctx d₂) (hf : Slot ctx d₃) :
    Test ctx (fun q => Old (d₁ q) (d₂ q) (d₃ q)) := by
  apply (((((markTest W Slot.new.up.up Slot.new.up Slot.new hh.up.up.up).imp
    ((Test.mem Slot.new hz.up.up.up).imp
      (markTest W Slot.new.up.up Slot.new.up Slot.new hf.up.up.up))).all).all).all).iff_of
  intro q m
  constructor
  · intro h j x z u
    have tr : Transitive N := fun _ k _ l => W.down k l
    obtain ⟨jm,bm⟩ := field_mem tr (W.down (hh.inside m) u)
    obtain ⟨xm,zm⟩ := field_mem tr bm
    exact h j jm x xm z zm u
  exact fun h j _ x _ z _ => h j x z

def pastTest (hh : Slot ctx d₁) (hs : Slot ctx d₂) (hz : Slot ctx d₃)
    (hv : Slot ctx d₄) (hb : Slot ctx d₅) (hw : Slot ctx d₆) (hc : Slot ctx d₇)
    (ha : Slot ctx d₈) (he : Slot ctx d₉) (hf : Slot ctx d₀) :
    Test ctx (fun q => Past (d₁ q) (d₂ q) (d₃ q) (d₄ q) (d₅ q) (d₆ q) (d₇ q)
      (d₈ q) (d₉ q) (d₀ q)) :=
  (Test.every W hs ((Test.mem Slot.new hz.up).imp (Test.mem Slot.new ha.up))).and
    ((oldTest W hh hz hf).and ((faithfulTest W hz hv hb ha he).and (faithfulTest W hz hw hc ha he)))

def standTest (hh : Slot ctx d₁) (hs : Slot ctx d₂) (hz : Slot ctx d₃)
    (hv : Slot ctx d₄) (hb : Slot ctx d₅) (hw : Slot ctx d₆) (hc : Slot ctx d₇)
    (hp : Slot ctx d₈) :
    Test ctx (fun q => Stand (d₁ q) (d₂ q) (d₃ q) (d₄ q) (d₅ q) (d₆ q) (d₇ q) (d₈ q)) := by
  have tr : Transitive N := fun _ k _ l => W.down k l
  exact (underTest tr hp hz).and
    (fieldTest tr hp (fun q r f => Field r fun _ g => Field g fun a E =>
      Past (d₁ q) (d₂ q) (d₃ q) (d₄ q) (d₅ q) (d₆ q) (d₇ q) a E f)
      (fieldTest tr Slot.new.up (fun (q : ZFSet.{u} × ZFSet.{u} × α) _ g =>
        Field g fun a E => Past (d₁ q.2.2) (d₂ q.2.2) (d₃ q.2.2) (d₄ q.2.2) (d₅ q.2.2) (d₆ q.2.2) (d₇ q.2.2) a E q.1)
        (fieldTest tr Slot.new (fun (q : ZFSet.{u} × ZFSet.{u} × ZFSet.{u} × ZFSet.{u} × α) a E =>
          Past (d₁ q.2.2.2.2) (d₂ q.2.2.2.2) (d₃ q.2.2.2.2) (d₄ q.2.2.2.2) (d₅ q.2.2.2.2) (d₆ q.2.2.2.2) (d₇ q.2.2.2.2) a E q.2.2.1)
          (pastTest W hh.up.up.up.up.up.up hs.up.up.up.up.up.up hz.up.up.up.up.up.up hv.up.up.up.up.up.up hb.up.up.up.up.up.up hw.up.up.up.up.up.up hc.up.up.up.up.up.up
            Slot.new.up Slot.new Slot.new.up.up.up.up))))
end
end MixedBV.Ground.Relative.Native.Signed.Fusion.WalkMarks
end
