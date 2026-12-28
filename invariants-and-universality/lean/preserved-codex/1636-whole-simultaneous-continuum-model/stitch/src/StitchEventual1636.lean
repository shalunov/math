import StitchImages1636
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
namespace IU1636.Relative
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound collect collect_df collect_iff)
open IU1634 IU1634.Native IU1634.Native.Lock IU1634.Native.Canvas
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize)
variable {V : ZFCModel.{0}} {P Q : Poset V} {G : Set V.obj}
  {X Y Z A B C D S T R k K o p q r a b f i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E w z n m d e : V.obj}
namespace Stitch
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open Exponents
variable {G H : GroupCode V} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {a' b' c' x' y' z' : Point G} {i' j' k' l' : V.N}
variable {B' C' K' : Point G → Prop} {T' : Circle V}
open Cyclic
open Cosets
open scoped commutatorElement
variable {R' S' F' L' P' : Point G → Point H → Prop} {u' v' w' : Point H}

def Late {V : ZFCModel.{0}} (P : V.N → Prop) := ∃ n, ∀ i, n ≤ i → P i
namespace Late
variable {P Q : V.N → Prop}
theorem now (a : Late P) : ∃ i, P i := by
  obtain ⟨n,t⟩ := a
  exact ⟨_,t n le_rfl⟩
theorem mono (a : Late P) (b : ∀ i, P i → Q i) : Late Q := by
  obtain ⟨n,t⟩ := a
  exact ⟨_,fun i h => b i (t i h)⟩
theorem both (a : Late P) (b : Late Q) : Late (V:=V) (fun n => P n ∧ Q n) := by
  obtain ⟨n,t⟩ := a
  obtain ⟨m,u⟩ := b
  rcases le_total n m with h|h
  · exact ⟨m,fun i l => ⟨t i (h.trans l),u i l⟩⟩
  exact ⟨n,fun i l => ⟨t i l,u i (h.trans l)⟩⟩
end Late

namespace Power
variable (C : Power H V.omega)

def null (x : Point C.H) := Late (V:=V) fun i => C.get x i.val = 1

theorem normal : Normal C.null := by
  refine ⟨⟨?_,⟨0,fun i _ => C.one i.nat⟩,?_,?_⟩,?_⟩
  · intro _ _ _ d
    apply DP.exN
    apply DP.allN
    exact (DP.leN (DN.read DF.here1) (DN.read (DF.here _))).imp
      (IU16410.DP.eqG (C.df d.up.up (DF.valN (DN.read (DF.here _)))) (DG.const _ _))
  · intro x y a b
    exact Late.mono (Late.both a b) (fun i h => by rw [C.times i.nat,h.1,h.2,mul_one])
  · intro x a
    exact Late.mono a (fun i h => by rw [C.inv i.nat,h,inv_one])
  intro x y a
  exact Late.mono a (fun i h => by
    rw [C.times i.nat,C.times i.nat,C.inv i.nat,h,mul_one,mul_inv_cancel])

variable {J' : GroupCode V} (q' : Cosets.Quot C.null J')

theorem equal (x y : Point C.H) : q'.val x = q'.val y ↔
    Late (V:=V) fun i => C.get x i.val = C.get y i.val := by
  rw [q'.eq_iff]
  unfold null Late
  exact exists_congr fun _ => forall_congr' fun i =>
    imp_congr Iff.rfl (by dsimp only;rw [C.times i.nat,C.inv i.nat,mul_inv_eq_one])

theorem factor (t : Cosets.Layer H) : Image.Factors (C.layer t) q' := by
  intro x y z w u v
  apply (C.equal q' _ _).mpr
  apply Late.mono (Late.both ((C.equal q' _ _).mp u) ((C.equal q' _ _).mp v))
  intro i a
  change C.get (C.br t x z) i.val = C.get (C.br t y w) i.val
  rw [C.br_at t i.nat,C.br_at t i.nat,a.1,a.2]

def target (t : Cosets.Layer H) := Image.layer (C.factor q' t)
end Power
end Stitch
end Interval
end IU1636.Relative
