import IU1772BranchesArgs
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Branches
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
variable {α : Type (u+1)} {ctx : Env M α}
variable {c d p : α → ZFSet.{u}} {v : α → Nat → ZFSet.{u}}
variable {W : Space M}
variable (B : GroundZF M)
include B

def argumentTest (φ : Sentence) (hc : Slot ctx c) (ho : Slot ctx d)
    (hp : Slot ctx p) (hv : Bundle W ctx v) :
    Test ctx (fun w => Forces M (c w) (d w) (p w) (v w) φ) := by
  induction φ generalizing α with
  | eq i j =>
    refine (hv i).bind B (r := fun w a => EqFormula.Forced M (c w) (d w) (p w) a (v w j)) ?_
    exact (hv j).up.bind B (r := fun w b =>
      EqFormula.Forced M (c w.2) (d w.2) (p w.2) w.1 b)
      (atomicEq W hc.up.up ho.up.up hp.up.up Slot.new.up Slot.new)
  | mem i j =>
    refine (hv i).bind B (r := fun w a => DecisionFormula.Member M (c w) (d w) (p w) a (v w j)) ?_
    exact (hv j).up.bind B (r := fun w b =>
      DecisionFormula.Member M (c w.2) (d w.2) (p w.2) w.1 b)
      (atomicMem W hc.up.up ho.up.up hp.up.up Slot.new.up Slot.new)
  | conj _ _ a b => exact (a hc ho hp hv).and (b hc ho hp hv)
  | neg _ a =>
    exact (((Test.mem Slot.new hc.up).and ((Test.edge W Slot.new hp.up ho.up).and
      (a hc.up ho.up Slot.new hv.up))).ex).not
  | ex _ a =>
    exact ((certificate W hc.up Slot.new).and
      (a hc.up ho.up hp.up (hv.up.more (.direct Slot.new)))).ex
end MixedBV.Ground.Relative.Native.Signed.Fusion.Branches
end
