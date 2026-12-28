import RecordsModels1636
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
variable {D' : GroupCode V} {m' : SortKind} {s' : Cosets.Layer G}
open Expansion
variable {c' : Character s'.K D'} {u' : Coding s' c' X}

namespace Bundle
variable (C : Bundle V m' I) (proofs : ∀ i, V.mem i I → Pass D' m' L E i)

def entry (D : GroupCode V) (x : Point C.H) (i : V.obj) := Point.read D (token V (C.get x i))

theorem entryD (D : GroupCode V) {x : 𝒳 → Point C.H} {i : 𝒳 → V.obj} (u : DG 𝒞 x) (a : DF 𝒞 i) :
    DG 𝒞 (fun t => C.entry D (x t) (i t)) :=
  DG.read (fieldDF _ true (fieldDF _ true (u.val.ev a)))

theorem entryInt (D : GroupCode V) (x : Point C.H) : Internal (C.entry D x) :=
  fun d => (C.entryD D (DG.const _ _) d).val

include proofs
theorem entry_v (e : V.mem i I) (x : Point C.H) :
    (C.entry D' x i).v = token V (C.get x i) :=
  congrArg Point.v (Point.read_v (G:=D') ⟨_,token_mem ((proofs i e).1 _ (C.mem e x))⟩)

theorem entry_mul (e : V.mem i I) (x y : Point C.H) (a : C.zone x) (b : C.zone y) :
    C.entry D' (x*y) i = C.entry D' x i * C.entry D' y i := by
  apply Point.ext
  rw [C.entry_v proofs e,C.prod e,(proofs i e).2.2.2.2.1 _ _ (C.mem e x) (C.mem e y) (a _ e) (b _ e),
    ←C.entry_v proofs e x,←C.entry_v proofs e y,Conjugation.atPoint]

theorem entry_one (e : V.mem i I) : C.entry D' 1 i = 1 := by
  have o := (C.layer proofs).central.sub.one
  have r := C.entry_mul proofs e _ _ o o
  rw [mul_one] at r
  exact mul_left_cancel (r.symm.trans (mul_one _).symm)

def character (op : Operator D' I) : Character (C.layer proofs).K D' where
  val x := op.apply (C.entry D' x)
  df := by
    intro _ _ x u
    exact op.df (Φ:=fun t => C.entry D' (x t)) (fun _ => C.entryInt _ _)
      (C.entryD D' u.up.up (DF.here _))
  times := fun x y a b =>
    op.times (C.entryInt _ _) (C.entryInt _ _) (C.entryInt _ _)
      (fun _ e => C.entry_mul proofs e x y a b)
end Bundle
end Records
end Interval
end IU1636.Relative
