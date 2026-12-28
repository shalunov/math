import NilRealization1636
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
namespace Nil
open Multiplication Language
open IU16410 (Sets)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj} {v : V.obj}

def InRange (V : ZFCModel.{0}) (X M x : V.obj) :=
  ∃ a b, V.mem a X ∧ V.mem b X ∧ op V M a b = x

def place (V : ZFCModel.{0}) (X M I L R x : V.obj) :=
  if InRange V X M x then atom V (V.ev I x)
  else datum V V.one (V.ev I x) (V.ev L (V.ev I x)) (V.ev R (V.ev I x))

theorem placeDF (V : ZFCModel.{0}) (X M I L R : V.obj) :
    DF (singleC V) (place V X M I L R) := by
  unfold place InRange atom datum op
  apply branch <;> cells1634

theorem tag (V : ZFCModel.{0}) (X M I L R x : V.obj) :
    soft V (place V X M I L R x) = V.ev I x := by
  unfold place
  split <;> simp only [atom,datum,soft,π₀_pair,π₁_pair]

theorem live (V : ZFCModel.{0}) (X M I L R x : V.obj) :
    hard V (place V X M I L R x) ≠ V.empty ↔ ¬ InRange V X M x := by
  unfold place
  split
  · rename_i h
    simp [h,atom,datum,hard]
  rename_i h
  simp [h,datum,hard,(Equations.tags_ne V).symm]

theorem Labeling.mem (s : Labeling V X o M F I L R) (h : V.mem x X) :
    V.mem (place V X M I L R x) (Carrier V) := by
  have g := ev_mem s.code h
  unfold place
  split
  · exact atom_mem g
  have u : V.mem V.one V.omegaTwo := successor (inf_two V) (zero_two V)
  exact pair_mem (pair_mem u g) (pair_mem (ev_mem s.left g) (ev_mem s.right g))

theorem Labeling.inj_place (s : Labeling V X o M F I L R) (a : V.mem x X) (b : V.mem y X)
    (h : place V X M I L R x = place V X M I L R y) : x = y := by
  have u := congrArg (soft V) h
  rw [tag,tag] at u
  exact ev_inj s.code s.inj a b u

theorem Labeling.raw_at (s : Labeling V X o M F I L R) (a : V.mem x X) (b : V.mem y X)
    (h : ¬ InRange V X M x) (g : ¬ InRange V X M y) :
    raw V F (place V X M I L R x) (place V X M I L R y) = V.ev I (op V M x y) := by
  simp only [place,h,g,ite_false,raw,datum,arg,res,π₀_pair,π₁_pair]
  exact s.reads _ _ a b

theorem Labeling.origin (s : Labeling V X o M F I L R) (h : Object V E X o M) :
    place V X M I L R o = base V := by
  have u : InRange V X M o := ⟨o,o,h.zero.1,h.zero.1,(h.zero.2 _ h.zero.1).1⟩
  rw [place,ite_eq_left u,s.zero]

end Nil
end Interval
end IU1636.Relative
