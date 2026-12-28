import RecordsCharacter1636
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

def markAt (V : ZFCModel.{0}) (i x j : V.obj) := if j=i then x else O V j
theorem markDF (V : ZFCModel.{0}) (i x : V.obj) : InternalFn V (markAt V i x) := by
  intro _ _ _ d
  unfold markAt
  apply branch
  · exact DP.eq d.up (DF.const _ _)
  · exact DF.const _ _
  exact unitDF V d

namespace Bundle
variable (C : Bundle V m' I) (e' : V.mem r I) (d' : Displays u' m' r)

def includeAt (x : Point G) : Point C.H :=
  ⟨vec V I (markAt V r (u'.val x)),C.domain.build (markDF V _ _) (by
    intro i a
    unfold markAt
    split
    · rename_i h
      rw [h,d'.domain]
      exact u'.mem _
    exact (C.tables i a).1)⟩

theorem fetch (a : V.mem i I) (x : Point G) :
    C.get (C.includeAt d' x) i = markAt V r (u'.val x) i :=
  valueAt (φ:=markAt V r (u'.val x)) (markDF V _ _) a

theorem elsewhere (a : V.mem i I) (b : i ≠ r) (x : Point G) :
    C.get (C.includeAt d' x) i = C.get 1 i := by
  rw [C.fetch d' a,markAt,ite_eq_right b,C.one a]

include e' in
theorem here (x : Point G) : C.get (C.includeAt d' x) r = u'.val x := by
  rw [C.fetch d' e',markAt,ite_eq_left rfl]

theorem userDF {x : 𝒳 → Point G} (a : DG 𝒞 x) :
    DG 𝒞 (fun t => C.includeAt d' (x t)) := by
  apply vectorsDF (φ:=fun t => markAt V r (u'.val (x t))) (fun _ => markDF V _ _)
  unfold markAt
  apply branch
  · exact DP.eq DF.here1 (DF.const _ _)
  · exact u'.df a.up.up
  exact unitDF V (DF.here _)

def inject : Arrow G C.H where
  val := C.includeAt d'
  df := C.userDF d'
  times := by
    intro x y
    apply C.ext
    intro i a
    by_cases b : i=r
    · subst i
      rw [C.prod a,C.here a d',C.here a d',C.here a d',d'.add]
    rw [C.prod a,C.elsewhere d' a b,C.elsewhere d' a b,C.elsewhere d' a b,←C.prod a,mul_one]
end Bundle
end Records
end Interval
end IU1636.Relative
