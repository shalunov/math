import IU1772StackLabel
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Stack
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
def Evidence (N U F n j K y : ZFSet.{u}) :=
  ∀ x ∈ n, x ∈ y ↔ ∃ p ∈ F, ∃ q ∈ N, q = part j U p ∧ pair x q ∈ K

def Bit (N V U Z F y i a : ZFSet.{u}) :=
  ∃ n ∈ N, pair i n ∈ V ∧ ∃ j ∈ N, Step i j ∧ ∃ g ∈ N, pair i g ∈ Z ∧
    ∃ K ∈ N, pair K a ∈ g ∧ Evidence N U F n j K y

def Assembled (N V U Z F H r y p : ZFSet.{u}) :=
  IsFunc H r p ∧ ∀ i ∈ H, ∀ a ∈ r, pair i a ∈ p → Bit N V U Z F y i a

section
variable {α : Type (u+1)} {ctx : Env N α}
    {x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ : α → ZFSet.{u}} (W : Space N)
include W

def evidenceTest (u : Slot ctx x₁) (f : Slot ctx x₂) (n : Slot ctx x₃)
    (j : Slot ctx x₄) (k : Slot ctx x₅) (y : Slot ctx x₆) :
    Test ctx (fun v => Evidence N (x₁ v) (x₂ v) (x₃ v) (x₄ v) (x₅ v) (x₆ v)) :=
  Test.every W n ((Test.mem Slot.new y.up).iff
    (Test.someIn W f.up (Test.ex
      ((partTest W j.up.up.up u.up.up.up Slot.new.up Slot.new).and
        (Test.edge W Slot.new.up.up Slot.new k.up.up.up)))))

def bitTest (v : Slot ctx x₁) (u : Slot ctx x₂) (z : Slot ctx x₃)
    (f : Slot ctx x₄) (y : Slot ctx x₅) (i : Slot ctx x₆) (a : Slot ctx x₇) :
    Test ctx (fun w => Bit N (x₁ w) (x₂ w) (x₃ w) (x₄ w) (x₅ w) (x₆ w) (x₇ w)) :=
  Test.ex ((Test.edge W i.up Slot.new v.up).and (Test.ex
    ((Test.Step W i.up.up Slot.new).and (Test.ex
      ((Test.edge W i.up.up.up Slot.new z.up.up.up).and (Test.ex
        ((Test.edge W Slot.new a.up.up.up.up Slot.new.up).and
          (evidenceTest W u.up.up.up.up f.up.up.up.up Slot.new.up.up.up Slot.new.up.up
            Slot.new y.up.up.up.up))))))))

def assembledTest (v : Slot ctx x₁) (u : Slot ctx x₂) (z : Slot ctx x₃)
    (f : Slot ctx x₄) (h : Slot ctx x₅) (r : Slot ctx x₆) (y : Slot ctx x₇) (p : Slot ctx x₈) :
    Test ctx (fun w => Assembled N (x₁ w) (x₂ w) (x₃ w) (x₄ w) (x₅ w) (x₆ w) (x₇ w) (x₈ w)) :=
  (Test.func W h r p).and (Test.every W h (Test.every W r.up
    ((Test.edge W Slot.new.up Slot.new p.up.up).imp
      (bitTest W v.up.up u.up.up z.up.up f.up.up y.up.up Slot.new.up Slot.new))))
end
end MixedBV.Ground.Relative.Native.Signed.Fusion.Stack
end
