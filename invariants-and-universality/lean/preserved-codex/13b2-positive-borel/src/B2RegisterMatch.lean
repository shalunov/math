import B2SignedPayoffs
import IU13BLTraceTests
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

open IU13B.ModelBT.Wadge

/-- Definitional test against the literal public predicate bodies in
IU13BSkipLabels, IU13BSkipRegister and IU13BSkipFour. The local lets
avoid introducing shadow declarations or importing branch proofs. -/
theorem registerProjection.expansion (P : V.obj → V.obj → Prop) :
    let Label {Γ : Type} {V : ZFCModel.{0}} (ρ₀ : Γ → Nat → V.obj) (f : Γ → V.obj) :=
      (∃ n, ∀ u, ρ₀ u n = f u) ∨ (∃ c, ∀ u, c = f u)
    let ScanTest {Γ : Type} (V : ZFCModel.{0}) (ρ₀ : Γ → Nat → V.obj) (P : Γ → V.obj → Prop) :=
      (∀ u, Rise.Event V (P u)) ∧
      ∃ (k : Nat → Γ → V.obj) (φ : Formula), (∀ n, Label (V := V) ρ₀ (k n)) ∧
        ∀ u r, φ.holds V.mem (push r (fun i => k i u)) ↔ P u r
    let Register (V : ZFCModel.{0}) (F : V.obj → V.obj) :=
      (∀ r, real V (F r)) ∧ ∀ {Γ : Type} {ρ₀ : Γ → Nat → V.obj} {I₀ : Γ → V.obj},
        Label (V := V) ρ₀ I₀ → ScanTest V ρ₀ (fun u r => V.mem (I₀ u) (F r))
    let Two (V : ZFCModel.{0}) (P : V.obj → V.obj → Prop) :=
      ∃ h : V.obj → V.obj → V.obj → V.obj → Prop,
        (∀ X Y Z W, Register V X → Register V Y → Register V Z → Register V W →
          Rise.Event V (fun r => h (X r) (Y r) (Z r) (W r))) ∧
        ∀ x y, real V x → real V y → (P x y ↔ ∃ z, real V z ∧ ∀ w, real V w → h x y z w)
    registerProjection V P = Two V P := rfl

end IU13B2.Dyadic.InternalTree.Loom
