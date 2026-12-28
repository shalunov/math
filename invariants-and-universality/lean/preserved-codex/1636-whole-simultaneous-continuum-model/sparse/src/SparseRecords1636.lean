import SparseFlags1636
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
namespace Sparse
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open BorelHosts (Reads Family Event)
open Discrete (Bits Standard constant)
variable {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {α β γ : V.obj → V.obj} {δ : V.obj → V.obj → V.obj}
variable {ρ σ : V.obj → Prop} {ψ : V.obj → V.obj → Prop}
open Charts
open IU16410 (FiniteSet)
open IU16410.Construct (sep sep_df sep_iff)
variable {P' : Presentation V X} {g h : V.obj}

variable (P' : Presentation V X)

abbrev domain (I : V.obj) := axes V I (cross V I P'.K)
def code (I S : V.obj) :=
  merge V I (cross V I P'.K) (flags P' I S) (data P' I S)

theorem codeD (I : V.obj) : InternalFn V (code P' I) :=
  fun a => mergeDF _ _ _ (flagsD P' _ a) (dataD P' _ a)

def active (V : ZFCModel.{0}) (I i y : V.obj) := V.mem i (column V I V.empty y)
def entry (I i y : V.obj) :=
  P'.read (column V P'.K i (column V (cross V I P'.K) V.one y))

theorem activeD (V : ZFCModel.{0}) (I : V.obj) : Internal2 V (active V I) :=
  fun a b => DP.mem a (columnDF _ _ (DF.const _ _) b)

theorem entryD (I : V.obj) : Binary V (entry P' I) :=
  fun a b => P'.decode (columnDF _ _ a (columnDF _ _ (DF.const _ _) b))

theorem on_code (u : V.mem i I) :
    active V I i (code P' I S) ↔ present P' S i := by
  unfold active code
  rw [merge_left _ _ (flags_mem P' _ _),flags_iff _ u]

theorem read_code (u : V.mem i I) (a : V.mem x X) (h : unique P' S i x) :
    entry P' I i (code P' I S) = x := by
  unfold entry code
  rw [merge_right _ _ (data_mem _ _ _),bits_eq _ u a h,P'.left _ a]

theorem entry_mem (I i y : V.obj) : V.mem (entry P' I i y) X :=
  P'.typed _ (column_mem _ _ _ _)

theorem active_event (u : V.mem i I) (b : Signal V Z A (domain P' I) α) :
    Event V Z A (fun t => active V I i (α t)) :=
  b.column (inc_left _ _ _) (bit_zero V) _ u

theorem entry_plot (a : Family V Z A) (d : InternalFn V α) (u : V.mem i I)
    (b : Signal V Z A (domain P' I) α) :
    P'.Plot Z A (fun t => entry P' I i (α t)) :=
  columns P' (fun _ h => h) u a
    (α:=fun t => column V (cross V I P'.K) V.one (α t))
    (fun t => columnDF _ _ (DF.const _ _) (d t)) (b.column (inc_right _ _ _) (bit_one V))
end Sparse
end Interval
end IU1636.Relative
