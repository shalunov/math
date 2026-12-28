import StitchCode1636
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
namespace Records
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
open Stitch

variable (C : Stitch.Power G I)

def Axis (i : V.obj) (x : Point C.H) :=
  ∀ j, V.mem j I → j ≠ i → C.get x j = 1

def Seed (J : V.obj) (x : Point C.H) (y : Point G) :=
  ∃ i, V.mem i J ∧ Axis C i x ∧ C.get x i = y

def Zero (A B : GroupCode V) (x : Point A) (y : Point B) := x=1 ∧ y=1

theorem zeroDF (A B : GroupCode V) : Formula (Zero A B) :=
  fun a b => (IU16410.DP.eqG a (DG.const _ _)).both (IU16410.DP.eqG b (DG.const _ _))

theorem seedDP {j : 𝒳 → V.obj} {x : 𝒳 → Point C.H} {y : 𝒳 → Point G} (a : DF 𝒞 j)
    (b : DG 𝒞 x) (c : DG 𝒞 y) : DP 𝒞 (fun t => Seed C (j t) (x t) (y t)) := by
  apply DP.some
  apply DP.both (DP.mem (DF.here _) a.up)
  apply DP.both _ (IU16410.DP.eqG (C.df b.up (DF.here _)) c.up)
  apply DP.every
  exact (DP.mem (DF.here _) (DF.const _ _)).imp
    ((DP.eq (DF.here _) DF.here1).neg.imp (IU16410.DP.eqG (C.df b.up.up (DF.here _)) (DG.const _ _)))

def HullAt (J : V.obj) := Closure (Zero C.H G) (Seed C J)

theorem hullDF (J : V.obj) : Formula (HullAt C J) :=
  Closure.formula (zeroDF _ _) (fun a b => seedDP C (DF.const _ _) a b)

theorem plane (J : V.obj) : Plane (HullAt C J) := Closure.plane _ _

theorem mono (b : V.sub J K) : Below (HullAt C J) (HullAt C K) :=
  Closure.mono (fun _ _ ⟨i,m,a⟩ => ⟨i,b _ m,a⟩)

theorem off (a : V.mem i I) (k : ¬V.mem i J) {x : Point C.H} {y} (v : HullAt C J x y) :
    C.get x i = 1 := by
  let B (x : Point C.H) := C.get x i = 1
  have g : Cyclic.Group B := Arrow.pull (C.eval a) (trivial G)
  refine restrict_source (B':=B) g ?_ ?_ v
  · rintro _ _ ⟨rfl,_⟩
    exact C.one a
  rintro z _ ⟨l,w,h,_⟩
  exact h i a (fun e => k (e.symm ▸ w))

end Records
end Interval
end IU1636.Relative
