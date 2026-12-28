import IntervalTasks1636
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

structure Switch (V : ZFCModel.{0}) where
  bit : V.obj → V.obj → Prop
  definable : ∀ {𝒳 : Type} {𝒞 : V.Ctx 𝒳} {a b}, DF 𝒞 a → DF 𝒞 b →
    DP 𝒞 (fun z => bit (a z) (b z))

namespace Switch
variable (s : Switch V)
def entry (x o i t : V.obj) := if s.bit i t then x else o
def row (I x o i : V.obj) := vec V I (s.entry x o i)

theorem entryDF (x o i : V.obj) : InternalFn V (s.entry x o i) := by
  intro _ _ _ d
  exact branch (s.definable (DF.const _ i) d.up) (DF.const _ x) (DF.const _ o)

theorem rowDF (I x o : V.obj) : InternalFn V (s.row I x o) := by
  intro _ _ g d
  apply vectorsDF (φ:=fun z => s.entry x o (g z)) (fun _ => s.entryDF _ _ _)
  exact branch (s.definable d.up.up.up (DF.here _).up) (DF.const _ x) (DF.const _ o)

theorem rowMem (hx : V.mem x X) (ho : V.mem o X) (I i : V.obj) : V.Map (s.row I x o i) I X := by
  apply vector (s.entryDF _ _ _)
  intro _ _
  unfold entry
  split <;> assumption

theorem entry_at (hx : V.mem x X) (ho : V.mem o X) (i : V.obj) (ht : V.mem t I) :
    V.ev (s.row I x o i) t = if s.bit i t then x else o :=
  (ev_map (s.rowMem hx ho I i) ht).trans (value (s.entryDF x o i) ht)

end Switch

def active (V : ZFCModel.{0}) (F : V.obj) : Switch V where
  bit i t := Run V F (π₀ V t) (π₁ V t) i
  definable := by
    intro _ 𝒞 _ _ a b
    have k := fieldDF V false b
    have r := fieldDF V true b
    have f := DF.const 𝒞 F
    exact (DP.mem a k).both ((DP.mem r k).both ((DP.atPair f a k).neg.both
      ((DP.atPair f r k).neg.both (DP.every ((DP.mem (DF.here _) k.up).imp
        ((DP.atPair f.up (DF.here _) k.up).imp
          ((DP.mem (DF.here _) a.up).iff (DP.mem (DF.here _) r.up))))))))

def top (V : ZFCModel.{0}) : Switch V where
  bit i t := i = π₀ V t
  definable := by
    intro _ _ _ _ a b
    exact DP.eq a (fieldDF V false b)

def free (V : ZFCModel.{0}) (F : V.obj) : Switch V where
  bit i t := ¬ Left V F (π₀ V t) (π₁ V t) i
  definable := by
    intro _ _ _ _ a b
    exact (DP.some (((active V F).definable (DF.here _) b.up).both
      ((DP.mem (DF.here _) a.up).both (DP.atPair (DF.const _ F) (DF.here _) a.up).neg))).neg

def need (V : ZFCModel.{0}) (F : V.obj) : Switch V where
  bit i t := ¬ Left V F (π₀ V t) (π₁ V t) i ∨ Right V F (π₀ V t) (π₁ V t) i
  definable := by
    intro _ _ _ _ a b
    exact ((free V F).definable a b).either (DP.some (((active V F).definable (DF.here _) b.up).both
      ((DP.mem a.up (DF.here _)).both (DP.atPair (DF.const _ F) a.up (DF.here _)))))

end Multiplication
end Interval
end IU1636.Relative
