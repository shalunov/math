import ClosureStack1636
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
namespace Closure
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
open Heisenberg (Twist null col both row)
open Summands (compose)
variable {X' Y' A' B' : GroupCode V} {R : Presentation V D.carrier}
variable {P₄ : Presentation V X'.carrier} {P₅ : Presentation V Y'.carrier}
variable {T : Twist (null G H)} {P₆ : Presentation V T.H.carrier}
open Adic (atN chart SequenceD assemble assembleD at_assemble entry samples)
variable {C : Cube G V.omega} {i' j' : V.N}

theorem choose (C : Cube G V.omega) (t : Bilinear H H G)
    (h : Abelian H) (k : AdicForms.Represents t)
    (x : Abelian X') (y : Abelian Y') (a : V.AtMost X'.carrier (V.power V.omega))
    (b : V.AtMost Y'.carrier (V.power V.omega)) (z : Bilinear X' Y' C.H) :
    ∃ (p : V.N → Arrow X' H) (q : V.N → Arrow Y' H), Joint p ∧ Joint q ∧
      ∀ i f g, t.val ((p i).val f) ((q i).val g) = atN C (z.val f g) i := by
  obtain ⟨L⟩ := Rational.dual X' h
  obtain ⟨R⟩ := Rational.dual Y' h
  obtain ⟨T⟩ := Heisenberg.twist (null L.H R.H) R.swap
  let P (i) (w : Point T.H) := ∀ f g,
    t.val (L.eval.val ((row T).val w) f) (R.eval.val ((col T).val w) g) =
      atN C (z.val f g) (N.read V i)
  obtain ⟨j,_,e⟩ := Guest.family (P:=P) V.omega (by
    intro _ _ i w d u
    apply IU16410.DP.allG
    apply IU16410.DP.allG
    exact IU16410.DP.eqG (t.df (L.eval.df ((row T).df u.up.up) (DG.read DF.here1))
      (R.eval.df ((col T).df u.up.up) (DG.read (DF.here _))))
      (C.df (z.df (DG.read DF.here1) (DG.read (DF.here _))) (DN.read d.up.up))) (by
    intro i _
    obtain ⟨p,q,m⟩ := k X' Y' x y a b (Residue.post z (coord C (N.read V i)))
    obtain ⟨s,f⟩ := L.chars p
    obtain ⟨r,g⟩ := R.chars q
    refine ⟨T.pair s r,fun α β => ?_⟩
    rw [Heisenberg.row_eq,Heisenberg.col_eq,f,g]
    exact m _ _)
  let w (i : V.N) := Point.read T.H (V.ev j i.val)
  refine ⟨fun i => Residue.right L.eval ((row T).val (w i)),
    fun i => Residue.right R.eval ((col T).val (w i)),
    fun i f => L.eval.df ((row T).df (DG.read ((DF.const _ j).ev i))) f,
    fun i f => R.eval.df ((col T).df (DG.read ((DF.const _ j).ev i))) f,?_⟩
  intro i f g
  have m := e i.val i.nat f g
  rw [N.read_val] at m
  exact m

end Closure
end Interval
end IU1636.Relative
