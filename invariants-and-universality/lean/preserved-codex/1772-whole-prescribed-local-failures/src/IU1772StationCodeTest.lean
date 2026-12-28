import IU1772StationCodeVector
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.StationCode
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
def Statement (W : Space M) (φ : Sentence) (A B O C n t X j χ V J s H R F : ZFSet.{u}) :=
  IndexedName W A B (vector W A O C n t X j χ V J s H R) φ t F

variable {α : Type (u+1)} {ctx : Env M α}
variable {p q a b c d e f g h i j k l x : α → ZFSet.{u}} (W : Space M)
def vectorTest (r : labels ctx) (hp : Slot ctx p)
    (ha : Slot ctx a) (hb : Slot ctx b) (hc : Slot ctx c) (hd : Slot ctx d) (he : Slot ctx e) (hf : Slot ctx f) (hg : Slot ctx g) (hh : Slot ctx h) (hi : Slot ctx i) (hj : Slot ctx j) (hk : Slot ctx k) (hl : Slot ctx l) :
    Bundle W ctx (fun w => vector W (p w) (a w) (b w) (c w) (d w) (e w) (f w) (g w) (h w) (i w) (j w) (k w) (l w)) := by
  have n₁ : Bundle W ctx (fun w i => check W (p w) (num i)) :=
    fun i => .old hp (r i)
  exact (((((((((((((n₁).more (.old hp hl)).more (.old hp hk)).more (.old hp hj)).more (.old hp hi)).more (.gen hp)).more (.old hp hh)).more (.old hp hg)).more (.old hp hf)).more (.old hp he)).more (.old hp hd)).more (.old hp hc)).more (.old hp hb)).more (.old hp ha)

def statementTest (B : GroundZF M) (φ : Sentence) (r : labels ctx) (hp : Slot ctx p) (hq : Slot ctx q)
    (ha : Slot ctx a) (hb : Slot ctx b) (hc : Slot ctx c) (hd : Slot ctx d) (he : Slot ctx e) (hf : Slot ctx f) (hg : Slot ctx g) (hh : Slot ctx h) (hi : Slot ctx i) (hj : Slot ctx j) (hk : Slot ctx k) (hl : Slot ctx l) (hx : Slot ctx x) :
    Test ctx (fun w => Statement W φ (p w) (q w) (a w) (b w) (c w) (d w) (e w) (f w) (g w) (h w) (i w) (j w) (k w) (l w) (x w)) :=
  nameTest B φ hp hq (vectorTest W r hp ha hb hc hd he hf hg hh hi hj hk hl) hd hx
end MixedBV.Ground.Relative.Native.Signed.Fusion.StationCode
end
