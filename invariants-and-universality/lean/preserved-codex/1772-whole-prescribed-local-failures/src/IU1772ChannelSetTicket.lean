import IU1772ChannelSetSeed
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.ChannelSet
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
def Ticket (W : Space M) (φ : Sentence) (P Q A O C n t X U H χ V J s R T j K D Z : ZFSet.{u}) :=
  ∃ Y ∈ M, BaseAt M t X U H j K D Y ∧
    ∃ F ∈ M, Statement W φ P Q O C n t Y j χ V J s R T F ∧ Lift W P Q A n t F Z

section
variable {α : Type (u+1)} {ctx : Env M α} {P Q A O C n t X U H χ V J s R T j K D Z : α → ZFSet.{u}}
def ticketTest (W : Space M) (B : GroundZF M) (φ : Sentence) (r : labels ctx)
    (hP : Slot ctx P) (hQ : Slot ctx Q) (hA : Slot ctx A) (hO : Slot ctx O) (hC : Slot ctx C) (hn : Slot ctx n) (ht : Slot ctx t) (hX : Slot ctx X) (hU : Slot ctx U) (hH : Slot ctx H) (hχ : Slot ctx χ) (hV : Slot ctx V) (hJ : Slot ctx J) (hs : Slot ctx s) (hR : Slot ctx R) (hT : Slot ctx T) (hj : Slot ctx j) (hK : Slot ctx K) (hD : Slot ctx D) (hZ : Slot ctx Z) :
    Test ctx (fun v => Ticket W φ (P v) (Q v) (A v) (O v) (C v) (n v) (t v) (X v) (U v) (H v) (χ v) (V v) (J v) (s v) (R v) (T v) (j v) (K v) (D v) (Z v)) :=
  ((baseTest W ht.up hX.up hU.up hH.up hj.up hK.up hD.up Slot.new).and
    ((statementTest W B φ r.up.up hP.up.up hQ.up.up hO.up.up hC.up.up hn.up.up ht.up.up
      Slot.new.up hj.up.up hχ.up.up hV.up.up hJ.up.up hs.up.up hR.up.up hT.up.up Slot.new).and
      (liftTest W B hP.up.up hQ.up.up hA.up.up hn.up.up ht.up.up Slot.new hZ.up.up)).ex).ex
end
end MixedBV.Ground.Relative.Native.Signed.Fusion.ChannelSet
end
