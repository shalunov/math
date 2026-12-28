import NilDecoder1636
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

open Palette (val2)
abbrev Carrier (V : ZFCModel.{0}) := four V V.omegaTwo
abbrev atom (V : ZFCModel.{0}) (i : V.obj) := datum V V.empty i V.empty V.empty
abbrev base (V : ZFCModel.{0}) := atom V V.empty

theorem atom_mem (h : V.mem i V.omegaTwo) : V.mem (atom V i) (Carrier V) :=
  pair_mem (pair_mem (zero_two V) h) (pair_mem (zero_two V) (zero_two V))

theorem small (V : ZFCModel.{0}) : V.AtMost (Carrier V) V.omegaTwo :=
  let m := cross_low (V.refl_bound V.omegaTwo) (V.refl_bound V.omegaTwo)
  cross_low m m

abbrev raw (V : ZFCModel.{0}) (F x y : V.obj) := val2 V F (arg V x) (res V y)
def Keep (V : ZFCModel.{0}) (E F x y : V.obj) :=
  hard V x ≠ V.empty ∧ hard V y ≠ V.empty ∧ ¬Flat V E ∧
    (Squares V E → x ≠ y) ∧ (Comm V E → raw V F x y = raw V F y x)

def host (V : ZFCModel.{0}) (E F x y : V.obj) :=
  atom V (if Keep V E F x y then raw V F x y else V.empty)

theorem fixed {𝒳 : Type} {𝒞 : V.Ctx 𝒳} (p : Prop) : DP 𝒞 (fun _ => p) := by
  have h := DP.eq (DF.const 𝒞 V.empty) (DF.const 𝒞 V.empty)
  by_cases e : p
  · exact h.congr fun _ => iff_of_true rfl e
  exact h.neg.congr fun _ => iff_of_false (fun w => w rfl) e

theorem rawDF (V : ZFCModel.{0}) (F : V.obj) : Binary V (raw V F) := by
  intro _ _ _ _ a b
  exact (DF.const _ F).ev ((argDF V a).ordered (resDF V b))

theorem hostDF (V : ZFCModel.{0}) (E F : V.obj) : Binary V (host V E F) := by
  intro _ 𝒞 _ _ a b
  have e := DF.const 𝒞 V.empty
  apply DF.ordered _ (e.ordered e)
  apply DF.ordered e
  apply branch _ (rawDF V F a b) e
  exact (DP.eq (hardDF V a.up) e.up).neg.both ((DP.eq (hardDF V b.up) e.up).neg.both
    ((fixed (Flat V E)).neg.both (((fixed (Squares V E)).imp (DP.eq a.up b.up).neg).both
      ((fixed (Comm V E)).imp (DP.eq (rawDF V F a.up b.up) (rawDF V F b.up a.up))))))

theorem host_closed (s : V.Product V.omegaTwo V.omegaTwo B) (d : Palette.Universal V B V.omegaTwo F)
    (E : V.obj) : OnSet V (Carrier V) (host V E F) := by
  intro x y a b
  apply atom_mem
  split
  · exact ev_mem d.1 (pair_of s (first (second a)) (second (second b)))
  exact zero_two V

theorem left (V : ZFCModel.{0}) (E F i x : V.obj) :
    host V E F (atom V i) x = base V := by
  unfold host
  rw [ite_eq_right (show ¬ Keep V E F (atom V i) x by simp [Keep,hard,atom,datum])]

theorem right (V : ZFCModel.{0}) (E F i x : V.obj) :
    host V E F x (atom V i) = base V := by
  unfold host
  rw [ite_eq_right (show ¬ Keep V E F x (atom V i) by simp [Keep,hard,atom,datum])]

end Nil
end Interval
end IU1636.Relative
