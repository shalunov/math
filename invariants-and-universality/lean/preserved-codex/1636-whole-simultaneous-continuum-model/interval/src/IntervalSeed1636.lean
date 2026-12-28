import IntervalSignal1636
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
  {X Y Z A B C D S T R k K o p q r a b f l i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E N u w z n m d e : V.obj}

namespace Multiplication
variable {μ ν : V.obj → V.obj → V.obj}

open scoped Classical
abbrev grid (V : ZFCModel.{0}) := TestsAt.square V

structure Seed (V : ZFCModel.{0}) where
  X : V.obj
  op : V.obj → V.obj → V.obj
  o : V.obj
  a : V.obj
  z : V.obj
  b : V.obj
  F : V.obj
  bin : Binary V op
  cl : OnSet V X op
  zero : Zero V X op o
  ha : V.mem a X
  hz : V.mem z X
  hb : V.mem b X
  nz : op (op a z) b ≠ o

namespace Seed
variable (s : Seed V)
abbrev prod := powerOp V (grid V) s.op

abbrev leftP := (active V s.F).row (grid V) s.a s.o
theorem leftP_df : InternalFn V s.leftP := (active V s.F).rowDF _ _ _
theorem leftP_map (i : V.obj) : V.Map (s.leftP i) (grid V) s.X :=
  (active V s.F).rowMem s.ha s.zero.1 _ _
theorem leftP_at (i : V.obj) (ht : V.mem t (grid V)) :
    V.ev (s.leftP i) t = if (active V s.F).bit i t then s.a else s.o :=
  (active V s.F).entry_at s.ha s.zero.1 i ht

abbrev zeroP := (active V s.F).row (grid V) s.o s.o
theorem zeroP_df : InternalFn V s.zeroP := (active V s.F).rowDF _ _ _
theorem zeroP_map (i : V.obj) : V.Map (s.zeroP i) (grid V) s.X :=
  (active V s.F).rowMem s.zero.1 s.zero.1 _ _
theorem zeroP_at (i : V.obj) (ht : V.mem t (grid V)) :
    V.ev (s.zeroP i) t = if (active V s.F).bit i t then s.o else s.o :=
  (active V s.F).entry_at s.zero.1 s.zero.1 i ht

abbrev rightP := (active V s.F).row (grid V) (s.op s.a s.z) s.o
theorem rightP_df : InternalFn V s.rightP := (active V s.F).rowDF _ _ _
theorem rightP_map (i : V.obj) : V.Map (s.rightP i) (grid V) s.X :=
  (active V s.F).rowMem (s.cl s.ha s.hz) s.zero.1 _ _
theorem rightP_at (i : V.obj) (ht : V.mem t (grid V)) :
    V.ev (s.rightP i) t = if (active V s.F).bit i t then (s.op s.a s.z) else s.o :=
  (active V s.F).entry_at (s.cl s.ha s.hz) s.zero.1 i ht

abbrev endW := (top V).row (grid V) s.b s.o
theorem endW_df : InternalFn V s.endW := (top V).rowDF _ _ _
theorem endW_map (i : V.obj) : V.Map (s.endW i) (grid V) s.X :=
  (top V).rowMem s.hb s.zero.1 _ _
theorem endW_at (i : V.obj) (ht : V.mem t (grid V)) :
    V.ev (s.endW i) t = if (top V).bit i t then s.b else s.o :=
  (top V).entry_at s.hb s.zero.1 i ht

abbrev endU := (top V).row (grid V) s.z s.o
theorem endU_df : InternalFn V s.endU := (top V).rowDF _ _ _
theorem endU_map (i : V.obj) : V.Map (s.endU i) (grid V) s.X :=
  (top V).rowMem s.hz s.zero.1 _ _
theorem endU_at (i : V.obj) (ht : V.mem t (grid V)) :
    V.ev (s.endU i) t = if (top V).bit i t then s.z else s.o :=
  (top V).entry_at s.hz s.zero.1 i ht

abbrev ctrlA := (free V s.F).row (grid V) s.z s.o
theorem ctrlA_df : InternalFn V s.ctrlA := (free V s.F).rowDF _ _ _
theorem ctrlA_map (i : V.obj) : V.Map (s.ctrlA i) (grid V) s.X :=
  (free V s.F).rowMem s.hz s.zero.1 _ _
theorem ctrlA_at (i : V.obj) (ht : V.mem t (grid V)) :
    V.ev (s.ctrlA i) t = if (free V s.F).bit i t then s.z else s.o :=
  (free V s.F).entry_at s.hz s.zero.1 i ht

abbrev ctrlC := (need V s.F).row (grid V) s.z s.o
theorem ctrlC_df : InternalFn V s.ctrlC := (need V s.F).rowDF _ _ _
theorem ctrlC_map (i : V.obj) : V.Map (s.ctrlC i) (grid V) s.X :=
  (need V s.F).rowMem s.hz s.zero.1 _ _
theorem ctrlC_at (i : V.obj) (ht : V.mem t (grid V)) :
    V.ev (s.ctrlC i) t = if (need V s.F).bit i t then s.z else s.o :=
  (need V s.F).entry_at s.hz s.zero.1 i ht

abbrev ctrlT := (free V s.F).row (grid V) s.b s.o
theorem ctrlT_df : InternalFn V s.ctrlT := (free V s.F).rowDF _ _ _
theorem ctrlT_map (i : V.obj) : V.Map (s.ctrlT i) (grid V) s.X :=
  (free V s.F).rowMem s.hb s.zero.1 _ _
theorem ctrlT_at (i : V.obj) (ht : V.mem t (grid V)) :
    V.ev (s.ctrlT i) t = if (free V s.F).bit i t then s.b else s.o :=
  (free V s.F).entry_at s.hb s.zero.1 i ht

structure Has (Y : V.obj) : Prop where
  leftP : ∀ i, V.mem i V.omegaTwo → V.mem (s.leftP i) Y
  zeroP : ∀ i, V.mem i V.omegaTwo → V.mem (s.zeroP i) Y
  rightP : ∀ i, V.mem i V.omegaTwo → V.mem (s.rightP i) Y
  endW : ∀ i, V.mem i V.omegaTwo → V.mem (s.endW i) Y
  endU : ∀ i, V.mem i V.omegaTwo → V.mem (s.endU i) Y
  ctrlA : ∀ i, V.mem i V.omegaTwo → V.mem (s.ctrlA i) Y
  ctrlC : ∀ i, V.mem i V.omegaTwo → V.mem (s.ctrlC i) Y
  ctrlT : ∀ i, V.mem i V.omegaTwo → V.mem (s.ctrlT i) Y

theorem Has.mono {s : Seed V} (h : s.Has X) (w : V.sub X Y) : s.Has Y :=
  ⟨fun i hi => w _ (h.leftP i hi),
   fun i hi => w _ (h.zeroP i hi),
   fun i hi => w _ (h.rightP i hi),
   fun i hi => w _ (h.endW i hi),
   fun i hi => w _ (h.endU i hi),
   fun i hi => w _ (h.ctrlA i hi),
   fun i hi => w _ (h.ctrlC i hi),
   fun i hi => w _ (h.ctrlT i hi)⟩

theorem prodMap (a : V.Map x (grid V) s.X) (b : V.Map y (grid V) s.X) :
    V.Map (s.prod x y) (grid V) s.X :=
  vector (opFn s.bin x y) (fun _ t => s.cl (ev_mem a t) (ev_mem b t))

theorem prodAt (a : V.Map x (grid V) s.X) (b : V.Map y (grid V) s.X) (e : V.mem t (grid V)) :
    V.ev (s.prod x y) t = s.op (V.ev x t) (V.ev y t) := powerVal s.bin s.cl a b e

end Seed
end Multiplication
end Interval
end IU1636.Relative
