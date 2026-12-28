import AlternationLine1636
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
namespace Alternation
open Balance
open Multiplication Language Expansion
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj → V.obj} {v : V.obj}
open IU16410.Construct (successor_ord)
variable {G : GroupCode V} {α β γ : V.obj → Point G} {p' q' : Point G}

variable (s : Letters G) (F : V.obj)

def played (p : Point G) (b : Switch V) (m : Point G) : Line s where
  val i j := Quad.placed p (if b.bit i j then m else 1)
  df := by
    intro X C f g u v
    have h : DG C (fun z => if b.bit (f z) (g z) then m else 1) := choiceG (b.definable u.up v.up) (DG.const _ m) (DG.const _ 1)
    exact ⟨DG.const _ _,h,DG.const _ _,h⟩
  ok := fun _ _ _ k => k.with_letter p (fun _ _ => ⟨_,rfl⟩)

def low (V : ZFCModel.{0}) : Switch V where
  bit i j := ¬ V.mem i j
  definable := fun x y => (DP.mem x y).neg

def high (V : ZFCModel.{0}) : Switch V where
  bit i j := ¬ V.mem j i
  definable := fun x y => (DP.mem y x).neg

def last (V : ZFCModel.{0}) (F : V.obj) : Switch V where
  bit i j := ¬ (V.mem j i ∧ V.atPair F j i)
  definable := fun x y => ((DP.mem y x).both (DP.atPair (DF.const _ _) y x)).neg

abbrev early (m : Point G) := played s 1 (low V) m
abbrev middle (m : Point G) := played s 1 (high V) m
abbrev finalRole (m : Point G) := played s m (last V F) m

def control : Line s where
  val i j := if i = j then Quad.control s else 1
  df := by
    intro _ _ _ _ x y
    have e := DP.eq x.up y.up
    constructor <;> simp only [apply_ite] <;> exact choiceG e (DG.const _ _) (DG.const _ _)
  ok := by
    intro i _ _ h
    apply h.with_control
    intro j _
    split
    · exact .inl rfl
    exact .inr rfl

def mark (m : Point G) : Line s where
  val i := impulse i (s.br m s.a)
  df := by
    intro _ _ _ _ x y
    exact ⟨choiceG (DP.eq x.up y.up) (DG.const _ _) (DG.const _ _),
      DG.const _ _,DG.const _ _,DG.const _ _⟩
  ok := by
    intro i _ _ h
    apply h.with_marked
    intro j _
    refine ⟨spike i (s.br m s.a) j,?_,rfl⟩
    unfold spike
    split
    · exact s.pair _ _
    exact s.central s.z_unit

def roster : List (Line s) := [early s s.b,early s s.c,middle s s.b,middle s s.c,
  finalRole s F s.b,finalRole s F s.c,mark s s.b,mark s s.c,control s]

end Alternation
end Interval
end IU1636.Relative
