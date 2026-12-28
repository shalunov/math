import ExpandIndependent1636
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
namespace Expand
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
open FiniteForm (Triple)
open Values (Linear)
variable {D E : GroupCode V} {B : Cube D V.omega} {L : Cube H V.omega}
variable {R : Presentation V D.carrier}
variable {i j k n m r s : V.N}
variable {x y z : Point C.H}
variable {f g : V.N → Point D}
open Cyclic (Basis whole hull_le)
open Summands (Compatible)
open Signs (put read_put kept putD act actD active codes save saved recover)
variable {φ ψ τ : Point C.H → Point D}
variable {Q : Cube D C.H.carrier}

def combine (a : Abelian D) (p q : Arrow G D) : Arrow G D where
  val x := p.val x * q.val x
  df t := (p.df t).mul (q.df t)
  times x y := by
    rw [p.times,q.times,mul_assoc,mul_assoc,←mul_assoc (p.val y),a (p.val y) (q.val x),mul_assoc]

theorem keep (t : Triple C n i x y z) (s : i ≠ k) (u : Point G) :
    Triple C n i (put C x k u) (put C y k u) (put C z k u) := by
  constructor
  · simp only [read_put,ite_eq_right s,t.1]
  intro j v e
  obtain ⟨m,p⟩ := t.2 j v e
  simp only [read_put,←m,←p,and_self]

namespace Rows
variable (F : Rows C I k φ)

theorem previous (b : Basis (whole G) I) (a : Abelian D) (v : k ≤ n) (e : i ≠ k)
    (h : Slot C n i φ) : Slot C n i F.val := by
  intro x y z t
  obtain ⟨l,r⟩ := t.2 k v e.symm
  rw [val,val,val,←l,←r]
  apply Heisenberg.same b (F.map z) (combine a (F.map x) (F.map y))
  intro u s
  change (F.map z).val u = (F.map x).val u * (F.map y).val u
  rw [F.letter _ _ s,F.letter _ _ s,F.letter _ _ s]
  exact h _ _ _ (keep t e u)

theorem valid (b : Basis (whole G) I) (a : Abelian D) (l : Prefix C n φ)
    (h : Allowed C n φ) : Allowed C n F.val := by
  intro i s x
  by_cases e : i=k
  · subst i
    exact kills F.internal (F.slot b l) x
  intro j t
  have u := Cosets.Arrow.pull (F.map x) (Cyclic.torsion a j)
  apply hull_le u _ _ (b.2.2.2 _ True.intro)
  intro y r
  rw [F.letter _ _ r]
  exact h i s _ j (by rw [read_put,ite_eq_right e];exact t)

theorem step (b : Basis (whole G) I) (a : Abelian D) (v : k ≤ n)
    (p : Active C I n k τ φ) : Active C I n k.next τ F.val := by
  refine ⟨F.initial b p.1 v,F.valid b a p.1 p.2.1,?_,
    fun x e => (F.agrees e v).trans (p.2.2.2 x e)⟩
  intro i t
  rcases (N.lt_next_iff.mp t).eq_or_lt with rfl|l
  · exact F.slot b p.1
  exact F.previous b a v l.ne (p.2.2.1 i l)
end Rows

end Expand
end Interval
end IU1636.Relative
