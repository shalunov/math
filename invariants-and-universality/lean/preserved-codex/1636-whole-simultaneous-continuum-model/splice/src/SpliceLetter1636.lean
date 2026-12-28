import WordFormsFinal1636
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
namespace Splice
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open BorelHosts (Reads Family Event)
open Discrete (Bits Standard constant)
variable {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {α β γ : V.obj → V.obj} {δ : V.obj → V.obj → V.obj}
variable {ρ σ : V.obj → Prop} {ψ : V.obj → V.obj → Prop}
open Charts Sparse Fold Exponents
variable {G H D' : GroupCode V}
variable {P' : Presentation V X} {Q' : Presentation V Y} {R' : Presentation V U}
open Cyclic
variable {C : Circle V} {n' j' : V.N}
variable {x' y' : Point G} {z' : Point H}  {i' k' : V.N}
variable {P₁ : Presentation V G.carrier} {P₂ : Presentation V H.carrier}
  {P₃ : Presentation V D'.carrier} {g h u v : V.obj}
open scoped commutatorElement
open Cosets
variable {T' W' : GroupCode V} {D : GroupCode V}
variable {b' : Bilinear G G D} {u' v' w' : Point D}
variable {L' : Cube D G.carrier} {m' : Bilinear G G D}
open TorsionPairs (Tor All tor)
variable {x y z : Point G} {i j n m : V.N}
variable {K : Point G → Prop}
open Residue (multiples)
open Rational (Clear)
open Summands (Compatible)
variable {q : Cosets.Quot (multiples G n) H} {F : Point H → Point D → Prop}
open Heisenberg (Exponent)
variable {R : Point G → Point H → Prop}
open Envelope (Cong congD)
open Normalized (Regular Internal)
open Adic (Data Completion Coherent SequenceD)
variable {F : Factorial V} {R : Presentation V D.carrier}
variable {L : Completion F P₁} {d : Data P₁} {a b c : Point L.H}
open Resolution (Integers)
open Heisenberg (powers_measurable Twist null col both)
open Rational (span span_group)
open Summands (compose)
variable {Z' : Integers V} {L' : Rational.Line V} {W : Sparse.Sum Z'.G I}
variable {P : Presentation V I} {Q : Presentation V Z'.G.carrier}
  {N : Presentation V W.H.carrier}
open AdicWord (Graph CompatibleWords Lattice Assignment Section projection)
open Resolution (Cover)
open AdicTor (Base)
open Rational (Dual)
open Normalized (along along_at inc cut)
variable {E : Cover V} {S : Base F} {Y : Dual E.K S.H} {v : Spread.Reading S E Y}
variable {M : CompatibleWords E.L (AdicWord.evaluation v)}
  {B : Sparse.Sum E.F Y.H.carrier} {N : Sparse.Sum E.K Y.H.carrier}
  {PB : Presentation V B.H.carrier} {PN : Presentation V N.H.carrier}
  {T : Twist (null S.H B.H)} {PT : Presentation V T.H.carrier}

theorem single (v : Spread.Reading S E Y) (M : CompatibleWords E.L (AdicWord.evaluation v))
    (y : Point Y.H) (f : Point E.F) :
    M.D.valid (M.D.U.pair (M.D.T.rat.atom y.v (E.q.val f)) (v.value.val y f)) := by
  let p := both M.D.U (compose E.q.toArrow (M.D.T.rat.axis y.v)) (Residue.right v.value y)
  have g := Cosets.Arrow.pull p M.D.subgroup
  have a : M.D.valid (p.val (E.q.sectionAt E.L.mark)) := by
    change M.D.valid (M.D.U.pair (M.D.T.rat.atom y.v (E.q.val _)) (v.value.val y _))
    rw [E.q.back]
    simpa only [AdicWord.evaluation,Point.read_v] using M.D.letter y.v y.mem
  have k (x : Point E.F) (h : E.q.val x = 1) : M.D.valid (p.val x) := by
    have b := E.r.back ((E.q.kernel x).mp h)
    change M.D.valid (M.D.U.pair ((M.D.T.rat.axis y.v).val (E.q.val x)) (v.value.val y x))
    rw [h,Arrow.one,M.D.pure,←b,v.agree]
    exact S.r.mem _
  obtain ⟨n,h,i,j,r⟩ := E.L.spans (E.q.val f)
  have t := k (power f n * delta (E.q.sectionAt E.L.mark) i j) (by
    simp only [delta,E.q.times,E.q.inverse,E.q.pow,E.q.back]
    exact r)
  have u : M.D.valid (p.val (power f n)) := by
    simpa only [mul_inv_cancel_right] using g.times t (g.inv (g.difference a i j))
  rw [p.pow] at u
  exact M.D.root _ h u

end Splice
end Interval
end IU1636.Relative
