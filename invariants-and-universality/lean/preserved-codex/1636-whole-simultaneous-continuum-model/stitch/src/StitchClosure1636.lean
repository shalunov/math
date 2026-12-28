import CosetsData1636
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

def Below (R S : Point G → Point H → Prop) := ∀ x y, R x y → S x y
def Closure (F S : Point G → Point H → Prop) (x : Point G) (y : Point H) :=
  ∀ r, Plane (CodeGraph G H r) → Below F (CodeGraph G H r) → Below S (CodeGraph G H r) →
    CodeGraph G H r x y

theorem planeDP (G H : GroupCode V) {a : 𝒳 → V.obj} (d : DF 𝒞 a) :
    DP 𝒞 (fun t => Plane (CodeGraph G H (a t))) := by
  unfold Plane CodeGraph
  apply DP.both (DP.atPair d (DF.const _ _) (DF.const _ _))
  apply DP.both
  · apply IU16410.DP.allG
    apply IU16410.DP.allG
    apply IU16410.DP.allG
    apply IU16410.DP.allG
    apply DP.imp (DP.atPair d.up.up.up.up (by expo1636) (by expo1636))
    apply DP.imp (DP.atPair d.up.up.up.up (by expo1636) (by expo1636))
    apply DP.atPair d.up.up.up.up <;> expo1636
  apply IU16410.DP.allG
  apply IU16410.DP.allG
  apply DP.imp (DP.atPair d.up.up (by expo1636) (by expo1636))
  apply DP.atPair d.up.up <;> expo1636

theorem varying {R : 𝒳 → Point G → Point H → Prop} {x : 𝒳 → Point G} {y : 𝒳 → Point H}
    (d : Formula F') (t : DP (bindC (bindC (bindC 𝒞))) (fun a =>
      R a.1.1.1 (Point.read G a.1.2) (Point.read H a.2))) (u : DG 𝒞 x) (v : DG 𝒞 y) :
    DP 𝒞 (fun a => Closure F' (R a) (x a) (y a)) := by
  unfold Closure Below
  apply DP.every
  apply DP.imp (planeDP G H (DF.here _))
  apply DP.imp
  · apply IU16410.DP.allG
    apply IU16410.DP.allG
    exact (d (DG.read DF.here1) (DG.read (DF.here _))).imp (by unfold CodeGraph;expo1636)
  apply DP.imp _ (DP.atPair (DF.here _) u.up.val v.up.val)
  apply IU16410.DP.allG
  apply IU16410.DP.allG
  exact t.imp (by unfold CodeGraph;expo1636)

namespace Closure
theorem formula (d : Formula F') (s : Formula S') : Formula (Closure F' S') :=
  fun a b => varying (R:=fun _ => S') d (s (DG.read DF.here1) (DG.read (DF.here _))) a b
theorem plane (F S : Point G → Point H → Prop) : Plane (Closure F S) :=
  ⟨fun _ p _ _ => p.1,fun _ _ _ _ a b r p u v => p.2.1 _ _ _ _ (a r p u v) (b r p u v),
    fun _ _ a r p u v => p.2.2 _ _ (a r p u v)⟩
theorem base (h : F' x' u') : Closure F' S' x' u' := fun _ _ b _ => b _ _ h
theorem seed (h : S' x' u') : Closure F' S' x' u' := fun _ _ _ b => b _ _ h
theorem mono (t : Below S' P') : Below (Closure F' S') (Closure F' P') :=
  fun _ _ a r p u v => a r p u (fun x y b => v x y (t _ _ b))
theorem le (d : Formula R') (p : Plane R') (a : Below F' R') (b : Below S' R') :
    Below (Closure F' S') R' := by
  obtain ⟨r,_,rfl⟩ := d.encode
  exact fun _ _ h => h r p a b
end Closure
end Stitch
end Interval
end IU1636.Relative
