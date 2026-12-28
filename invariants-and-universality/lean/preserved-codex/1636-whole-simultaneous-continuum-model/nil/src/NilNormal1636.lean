import ExpansionRelative1636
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

def Triple (V : ZFCModel.{0}) (X o : V.obj) (μ : V.obj → V.obj → V.obj) :=
  ∀ ⦃x y z⦄, V.mem x X → V.mem y X → V.mem z X → μ (μ x y) z = o

abbrev op (V : ZFCModel.{0}) (M x y : V.obj) := V.ev M (V.ordered x y)

def Data (V : ZFCModel.{0}) (n p X o M v r : V.obj) :=
  OnSet V X (op V M) ∧ Assoc V X (op V M) ∧ Zero V X (op V M) o ∧
  Triple V X o (op V M) ∧ V.Map v V.omega X ∧
    Equations.Reads V V.one X o (fun _ => op V M) v r n p

def Evaluates (V : ZFCModel.{0}) (n p i : V.obj) (f : V.obj → V.obj → V.obj → V.obj) :=
  ∀ X o M v r, Data V n p X o M v r → V.ev r i = f M o v

def Normal (V : ZFCModel.{0}) (n p i : V.obj) :=
  Evaluates V n p i (fun _ o _ => o) ∨
    (∃ j, V.mem j V.omega ∧ Evaluates V n p i (fun _ _ v => V.ev v j)) ∨
    ∃ j k, V.mem j V.omega ∧ V.mem k V.omega ∧
      Evaluates V n p i (fun M _ v => op V M (V.ev v j) (V.ev v k))

theorem dataDP {𝒳 : Type} {𝒞 : V.Ctx 𝒳} {X o M v r : 𝒳 → V.obj}
    (a : DF 𝒞 X) (b : DF 𝒞 o) (d : DF 𝒞 M) (e : DF 𝒞 v) (h : DF 𝒞 r) :
    DP 𝒞 (fun z => Data V n p (X z) (o z) (M z) (v z) (r z)) := by
  unfold Data OnSet Assoc Multiplication.Zero Triple op Equations.Reads Equations.Step
  repeat first | apply DP.mem | apply DP.eq | apply DP.graph
               | apply DP.both | apply DP.either | apply DP.imp | apply DP.some | apply DP.every
               | apply DF.ordered | apply DF.ev | apply DF.here | apply DF.const
               | exact a | exact b | exact e | exact h
               | exact (DF.here _).up | exact (DF.here _).up.up | exact (DF.here _).up.up.up
               | exact h.up | exact h.up.up | exact h.up.up.up.up
               | exact e.up.up
               | exact d.up | exact d.up.up | exact d.up.up.up | exact d.up.up.up.up
               | exact b.up | exact b.up.up.up
               | exact a.up | exact a.up.up | exact a.up.up.up

theorem normalDP (n p : V.obj) : DP (singleC V) (Normal V n p) := by
  unfold Normal Evaluates op
  repeat first | apply dataDP | apply DP.mem | apply DP.eq | apply DP.both | apply DP.either
               | apply DP.imp | apply DP.some | apply DP.every | apply DF.ordered | apply DF.ev
               | apply DF.here | apply DF.const
               | exact DF.here1 | exact DF.here2 | exact DF.here3 | exact DF.here4
               | exact DF.here5 | exact DF.here6
               | exact DF.input5 | exact DF.input6 | exact DF.input7

end Nil
end Interval
end IU1636.Relative
