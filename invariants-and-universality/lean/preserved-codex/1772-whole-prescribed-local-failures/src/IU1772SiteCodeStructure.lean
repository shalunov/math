import IU1772SiteCodeStages
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.SiteCode
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
def Layout (W : Space M) (φ : Sentence) (L P Q A O C n t e F R U Y Z : ZFSet.{u}) :=
  ∃ H ∈ M, H = host M t A ∧
  ∃ T ∈ M, T = trimTable M P n t e ∧
  ∃ I ∈ M, I = request M t A ∅ ∧
  ∃ X ∈ M, X = contents n t e P Q F R A U I H T ∧
  ∃ D ∈ M, D = raw M A n t e ∧ Stages W φ L P Q A O C n t X U H T e D Y Z

section
variable {α : Type (u+1)} {ctx : Env M α} {L P Q A O C n t e F R U Y Z : α → ZFSet.{u}}
def testLayout (W : Space M) (B : GroundZF M) (φ : Sentence) (r : labels ctx)
    (hL : Slot ctx L) (hP : Slot ctx P) (hQ : Slot ctx Q) (hA : Slot ctx A) 
    (hO : Slot ctx O) (hC : Slot ctx C) (hn : Slot ctx n) (ht : Slot ctx t) 
    (he : Slot ctx e) (hF : Slot ctx F) (hR : Slot ctx R) (hU : Slot ctx U) 
    (hY : Slot ctx Y) (hZ : Slot ctx Z) :
    Test ctx (fun w => Layout W φ (L w) (P w) (Q w) (A w) (O w) (C w) (n w) (t w) (e w) (F w) (R w) (U w) (Y w) (Z w)) :=
  ((hostTest W ht.up hA.up Slot.new).and
    ((trimTest W hP.up.up hn.up.up ht.up.up he.up.up Slot.new).and
      ((requestTest W ht.up.up.up hA.up.up.up Slot.new).and
        ((contentsTest W hn.up.up.up.up ht.up.up.up.up he.up.up.up.up hP.up.up.up.up hQ.up.up.up.up hF.up.up.up.up hR.up.up.up.up hA.up.up.up.up hU.up.up.up.up Slot.new.up Slot.new.up.up.up Slot.new.up.up Slot.new).and
          ((rawTest W hA.up.up.up.up.up hn.up.up.up.up.up ht.up.up.up.up.up he.up.up.up.up.up Slot.new).and
            (testStages W B φ r.up.up.up.up.up hL.up.up.up.up.up hP.up.up.up.up.up hQ.up.up.up.up.up hA.up.up.up.up.up hO.up.up.up.up.up hC.up.up.up.up.up hn.up.up.up.up.up ht.up.up.up.up.up Slot.new.up hU.up.up.up.up.up Slot.new.up.up.up.up Slot.new.up.up.up he.up.up.up.up.up Slot.new hY.up.up.up.up.up hZ.up.up.up.up.up)).ex).ex).ex).ex).ex
end

def Continuation (W : Space M) (φ : Sentence) (L P Q O C n t e Y Z : ZFSet.{u}) :=
  ∃ V ∈ M, V = prod t t ∧
  ∃ K ∈ M, Pow M V K ∧
  ∃ F ∈ M, F = first M n t K ∧
  ∃ R ∈ M, R = pairSep (graphLe M) F F ∧
  ∃ A ∈ M, A = prod P F ∧
  ∃ U ∈ M, U = pairSep (tandem M Q R) A A ∧ Layout W φ L P Q A O C n t e F R U Y Z

section
variable {α : Type (u+1)} {ctx : Env M α} {L P Q O C n t e Y Z : α → ZFSet.{u}}
def testContinuation (W : Space M) (B : GroundZF M) (φ : Sentence) (r : labels ctx)
    (hL : Slot ctx L) (hP : Slot ctx P) (hQ : Slot ctx Q) (hO : Slot ctx O) 
    (hC : Slot ctx C) (hn : Slot ctx n) (ht : Slot ctx t) (he : Slot ctx e) 
    (hY : Slot ctx Y) (hZ : Slot ctx Z) :
    Test ctx (fun w => Continuation W φ (L w) (P w) (Q w) (O w) (C w) (n w) (t w) (e w) (Y w) (Z w)) :=
  ((cross W ht.up ht.up Slot.new).and
    ((powIs W Slot.new.up Slot.new).and
      ((firstTest W hn.up.up.up ht.up.up.up Slot.new.up Slot.new).and
        ((graphOrder W Slot.new.up Slot.new).and
          ((cross W hP.up.up.up.up.up Slot.new.up.up Slot.new).and
            ((tandemTest W Slot.new.up hQ.up.up.up.up.up.up Slot.new.up.up Slot.new).and
            (testLayout W B φ r.up.up.up.up.up.up hL.up.up.up.up.up.up hP.up.up.up.up.up.up hQ.up.up.up.up.up.up Slot.new.up hO.up.up.up.up.up.up hC.up.up.up.up.up.up hn.up.up.up.up.up.up ht.up.up.up.up.up.up he.up.up.up.up.up.up Slot.new.up.up.up Slot.new.up.up Slot.new hY.up.up.up.up.up.up hZ.up.up.up.up.up.up)).ex).ex).ex).ex).ex).ex
end
end MixedBV.Ground.Relative.Native.Signed.Fusion.SiteCode
end
