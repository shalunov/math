import IU1772BranchesForces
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
def Row (W : Space M) (C O : ZFSet.{u}) (v : Nat → ZFSet.{u}) (φ : Sentence)
    (i p σ : ZFSet.{u}) :=
  Cert M C σ ∧ Forces M C O p (push σ (push (check W C i) v)) φ

def IndexedName (W : Space M) (C O : ZFSet.{u}) (v : Nat → ZFSet.{u}) (φ : Sentence)
    (t F : ZFSet.{u}) :=
  (∀ z ∈ F, split M z fun σ p => p ∈ C ∧ ∃ i ∈ t, Row W C O v φ i p σ) ∧
    ∀ i ∈ t, ∀ p ∈ C, (∃ σ ∈ M, Row W C O v φ i p σ) →
      ∃ σ ∈ M, pair σ p ∈ F ∧ Row W C O v φ i p σ

variable {α : Type (u+1)} {ctx : Env M α}
variable {c d p x y t f g k : α → ZFSet.{u}} {v : α → Nat → ZFSet.{u}}
variable {W : Space M}
variable (B : GroundZF M)
include B
def rowTest (φ : Sentence) (hc : Slot ctx c) (ho : Slot ctx d) (hv : Bundle W ctx v)
    (hi : Slot ctx x) (hp : Slot ctx p) (hs : Slot ctx y) :
    Test ctx (fun w => Row W (c w) (d w) (v w) φ (x w) (p w) (y w)) :=
  (certificate W hc hs).and
    (argumentTest B φ hc ho hp ((hv.more (.old hc hi)).more (.direct hs)))

def nameTest (φ : Sentence) (hc : Slot ctx c) (ho : Slot ctx d) (hv : Bundle W ctx v)
    (ht : Slot ctx t) (hf : Slot ctx f) :
    Test ctx (fun w => IndexedName W (c w) (d w) (v w) φ (t w) (f w)) :=
  (Test.every W hf (splitTest W Slot.new (fun w σ p => p ∈ c w.2 ∧ ∃ i ∈ t w.2,
      Row W (c w.2) (d w.2) (v w.2) φ i p σ)
    ((Test.mem Slot.new hc.up.up.up).and
      (Test.someIn W ht.up.up.up (rowTest B φ hc.up.up.up.up ho.up.up.up.up hv.up.up.up.up
        Slot.new Slot.new.up Slot.new.up.up))))).and
    (Test.every W ht (Test.every W hc.up
      ((Test.ex (rowTest B φ hc.up.up.up ho.up.up.up hv.up.up.up Slot.new.up.up Slot.new.up Slot.new)).imp
        (Test.ex ((Test.edge W Slot.new Slot.new.up hf.up.up.up).and
          (rowTest B φ hc.up.up.up ho.up.up.up hv.up.up.up Slot.new.up.up Slot.new.up Slot.new))))))
end MixedBV.Ground.Relative.Native.Signed.Fusion.Branches
end
