import IU1772SiteFamilyPool
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.SiteFamily
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
section
variable {α : Type (u+1)} {ctx : Env M α} {L V T E i n t e : α → ZFSet.{u}}
def testRow (W : Space M)
    (hL : Slot ctx L) (hV : Slot ctx V) (hT : Slot ctx T) (hE : Slot ctx E) 
    (hi : Slot ctx i) (hn : Slot ctx n) (ht : Slot ctx t) (he : Slot ctx e) :
    Test ctx (fun w => Labels (L w) (V w) (T w) (E w) (i w) (n w) (t w) (e w)) :=
  ((Test.mem hn hL).and
    ((Test.mem ht hL).and
      ((Test.mem he hL).and
        ((Test.edge W hi hn hV).and
          ((Test.edge W hi ht hT).and
            (Test.edge W hi he hE))))))
end

def Location (W : Space M) (φ : Sentence) (L V T E U A R O C i Y Z : ZFSet.{u}) :=
  ∃ n ∈ M, ∃ t ∈ M, ∃ e ∈ M, Labels L V T E i n t e ∧
  ∃ P ∈ M, P = fiber U A i ∧
  ∃ Q ∈ M, Q = pairSep (AtLe R i) P P ∧ Continuation W φ L P Q O C n t e Y Z

section
variable {α : Type (u+1)} {ctx : Env M α} {L V T E U A R O C i Y Z : α → ZFSet.{u}}
def testLocation (W : Space M) (B : GroundZF M) (φ : Sentence) (r : labels ctx)
    (hL : Slot ctx L) (hV : Slot ctx V) (hT : Slot ctx T) (hE : Slot ctx E) 
    (hU : Slot ctx U) (hA : Slot ctx A) (hR : Slot ctx R) (hO : Slot ctx O) 
    (hC : Slot ctx C) (hi : Slot ctx i) (hY : Slot ctx Y) (hZ : Slot ctx Z) :
    Test ctx (fun w => Location W φ (L w) (V w) (T w) (E w) (U w) (A w) (R w) (O w) (C w) (i w) (Y w) (Z w)) :=
  ((testRow W hL.up.up.up hV.up.up.up hT.up.up.up hE.up.up.up hi.up.up.up Slot.new.up.up Slot.new.up Slot.new).and
    ((fiberTest W hU.up.up.up.up hA.up.up.up.up hi.up.up.up.up Slot.new).and
      ((atOrder W Slot.new.up hR.up.up.up.up.up hi.up.up.up.up.up Slot.new).and
        (testContinuation W B φ r.up.up.up.up.up hL.up.up.up.up.up Slot.new.up Slot.new hO.up.up.up.up.up hC.up.up.up.up.up Slot.new.up.up.up.up Slot.new.up.up.up Slot.new.up.up hY.up.up.up.up.up hZ.up.up.up.up.up)).ex).ex).ex.ex.ex
end
end MixedBV.Ground.Relative.Native.Signed.Fusion.SiteFamily
end
