import IU1772SiteCodePacking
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
def Anchored (W : Space M) (φ : Sentence) (L P Q A O C n t X U H T e B₀ Ω S : ZFSet.{u}) :=
  ∃ R ∈ M, R = prod e t ∧
  ∃ χ ∈ M, Ample M L P R X χ ∧
  ∃ J ∈ M, ∃ s ∈ M, NumbersFor M P χ J s ∧
  ∃ V ∈ M, V = prod χ χ ∧ Catalogue W φ P Q A O C n t X U H χ V J s R T B₀ e Ω S

section
variable {α : Type (u+1)} {ctx : Env M α} {L P Q A O C n t X U H T e B₀ Ω S : α → ZFSet.{u}}
def testAnchored (W : Space M) (B : GroundZF M) (φ : Sentence) (r : labels ctx)
    (hL : Slot ctx L) (hP : Slot ctx P) (hQ : Slot ctx Q) (hA : Slot ctx A) 
    (hO : Slot ctx O) (hC : Slot ctx C) (hn : Slot ctx n) (ht : Slot ctx t) 
    (hX : Slot ctx X) (hU : Slot ctx U) (hH : Slot ctx H) (hT : Slot ctx T) 
    (he : Slot ctx e) (hB₀ : Slot ctx B₀) (hΩ : Slot ctx Ω) (hS : Slot ctx S) :
    Test ctx (fun w => Anchored W φ (L w) (P w) (Q w) (A w) (O w) (C w) (n w) (t w) (X w) (U w) (H w) (T w) (e w) (B₀ w) (Ω w) (S w)) :=
  ((cross W he.up ht.up Slot.new).and
    ((ampleTest W hL.up.up hP.up.up Slot.new.up hX.up.up Slot.new).and
      ((numbersTest W hP.up.up.up.up Slot.new.up.up Slot.new.up Slot.new).and
        ((cross W Slot.new.up.up.up Slot.new.up.up.up Slot.new).and
          (catalogueTest W B φ r.up.up.up.up.up hP.up.up.up.up.up hQ.up.up.up.up.up hA.up.up.up.up.up hO.up.up.up.up.up hC.up.up.up.up.up hn.up.up.up.up.up ht.up.up.up.up.up hX.up.up.up.up.up hU.up.up.up.up.up hH.up.up.up.up.up Slot.new.up.up.up Slot.new Slot.new.up.up Slot.new.up Slot.new.up.up.up.up hT.up.up.up.up.up hB₀.up.up.up.up.up he.up.up.up.up.up hΩ.up.up.up.up.up hS.up.up.up.up.up)).ex).ex.ex).ex).ex
end

def Stages (W : Space M) (φ : Sentence) (L P Q A O C n t X U H T e D Y Z : ZFSet.{u}) :=
  ∃ R ∈ M, R = books M D t ∧
  ∃ B₀ ∈ M, Book.Scheduled e R B₀ ∧
  ∃ Ω ∈ M, Pow M D Ω ∧
  ∃ S ∈ M, Anchored W φ L P Q A O C n t X U H T e B₀ Ω S ∧
  ∃ Γ ∈ M, Governed e Ω Γ (Prefix.Step M D Ω t U S B₀ H) ∧
    Y = current M D Ω (letters t) e Γ ∧ Z = pairSep (StepLe M U) Y Y

section
variable {α : Type (u+1)} {ctx : Env M α} {L P Q A O C n t X U H T e D Y Z : α → ZFSet.{u}}
def testStages (W : Space M) (B : GroundZF M) (φ : Sentence) (r : labels ctx)
    (hL : Slot ctx L) (hP : Slot ctx P) (hQ : Slot ctx Q) (hA : Slot ctx A) 
    (hO : Slot ctx O) (hC : Slot ctx C) (hn : Slot ctx n) (ht : Slot ctx t) 
    (hX : Slot ctx X) (hU : Slot ctx U) (hH : Slot ctx H) (hT : Slot ctx T) 
    (he : Slot ctx e) (hD : Slot ctx D) (hY : Slot ctx Y) (hZ : Slot ctx Z) :
    Test ctx (fun w => Stages W φ (L w) (P w) (Q w) (A w) (O w) (C w) (n w) (t w) (X w) (U w) (H w) (T w) (e w) (D w) (Y w) (Z w)) :=
  ((bookTest W hD.up ht.up Slot.new).and
    ((scheduledTest W he.up.up Slot.new.up Slot.new).and
      ((powIs W hD.up.up.up Slot.new).and
        ((testAnchored W B φ r.up.up.up.up hL.up.up.up.up hP.up.up.up.up hQ.up.up.up.up hA.up.up.up.up hO.up.up.up.up hC.up.up.up.up hn.up.up.up.up ht.up.up.up.up hX.up.up.up.up hU.up.up.up.up hH.up.up.up.up hT.up.up.up.up he.up.up.up.up Slot.new.up.up Slot.new.up Slot.new).and
          ((governed W he.up.up.up.up.up hD.up.up.up.up.up Slot.new.up.up ht.up.up.up.up.up hU.up.up.up.up.up Slot.new.up Slot.new.up.up.up hH.up.up.up.up.up Slot.new).and
            ((nowTest W hD.up.up.up.up.up Slot.new.up.up ht.up.up.up.up.up he.up.up.up.up.up Slot.new hY.up.up.up.up.up).and
            (orderTest W hU.up.up.up.up.up hY.up.up.up.up.up hZ.up.up.up.up.up))).ex).ex).ex).ex).ex
end
end MixedBV.Ground.Relative.Native.Signed.Fusion.SiteCode
end
