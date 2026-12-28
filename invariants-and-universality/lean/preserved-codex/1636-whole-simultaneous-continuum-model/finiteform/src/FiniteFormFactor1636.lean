import FiniteFormRange1636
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
namespace FiniteForm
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
open Cyclic (Arrow part partD)
open Adic (atN chart SequenceD assemble assembleD at_assemble entry samples)
open Normalized (Internal Regular)
open Summands (compose)
variable {C : Cube G V.omega} {i' j' n m : V.N} {u w v l s : V.obj}
variable {P₁ : Presentation V G.carrier} {P₂ : Presentation V H.carrier}
variable {x' y' z' : Point G} {p' : Point C.H} {T : Closure.Self V}
variable {𝒟 : Type} {𝒲 : V.Ctx 𝒟}

theorem factor {F : V.obj → Point T.H}
    (c : V.Equinum (V.power V.omega) V.omegaTwo) (u : V.AtMost U V.omegaTwo)
    (h : V.sub (V.ev X n.val) U) (a : V.ev X n.val = H.carrier)
    (b : V.ev M n.val = H.mul) (g : Abelian H)
    (d : InternalFn V (fun x => (F x).v)) (t : Form U X M n.next.val F) :
    ∃ (f : V.obj → Point T.H) (q : Arrow H T.H), InternalFn V (fun x => (f x).v) ∧
      Form U X M n.val f ∧
      ∀ x, Word V U X n.val x → ∀ y, T.t.val (f x) (q.val y) = F (plug V n.val x y.v) := by
  obtain ⟨D⟩ := Rational.dual H T.comm
  obtain ⟨φ,e,l,r⟩ := curry D h a b d t
  obtain ⟨W,o⟩ := words U X n.val
  have j := bound c u (X:=X) (n:=n) (W:=W) (fun _ => (o _).mp)
  obtain ⟨J,k,s,m,i,p⟩ := range (φ:=φ) e j D.swap
  let α x := Point.read J (φ x).v
  have z (x) (t : Word V U X n.val x) : k.val (α x) = φ x := p x ((o x).mpr t)
  have v : Form U X M n.val α := by
    intro j w x y u a b c d
    apply i
    rw [k.times,z _ a,z _ b,z _ c]
    exact l _ w _ _ _ a b c d
  have y : V.AtMost H.carrier V.omegaTwo := IU16410.ZFCModel.trans
    (sub_bound (show V.sub H.carrier U from a ▸ h)) u
  obtain ⟨f,q,_,_,m⟩ := T.exact_val J H s g (IU16410.ZFCModel.trans m (sym_bound c))
    (IU16410.ZFCModel.trans y (sym_bound c)) (Truncation.pull D.eval k (Closure.idMap H))
  refine ⟨fun x => f.val (α x),q,fun x => (f.df (DG.read (e x))).val,?_,?_⟩
  · intro j w x y u a b c d
    dsimp only
    rw [v j w _ _ _ a b c d,f.times]
  intro x w y
  refine (m (α x) y).trans ?_
  change D.eval.val (k.val (α x)) y = _
  rw [z x w,r _ w]

end FiniteForm
end Interval
end IU1636.Relative
