import FiniteFormSlice1636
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

theorem atom_product (a b : Point H) :
    (a*b).v = V.ev H.mul (V.ordered a.v b.v) := by
  obtain ⟨_,d,m⟩ := H.binary
  exact (ev_map m ((d _).mpr ⟨_,_,a.mem,b.mem,rfl⟩)).symm

theorem curry (D : Rational.Dual H G) {F : V.obj → Point G}
    (h : V.sub (V.ev X n.val) U) (a : V.ev X n.val = H.carrier)
    (b : V.ev M n.val = H.mul) (d : InternalFn V (fun x => (F x).v))
    (t : Form U X M n.next.val F) :
    ∃ f : V.obj → Point D.H, InternalFn V (fun x => (f x).v) ∧ Form U X M n.val f ∧
      ∀ x, Word V U X n.val x → ∀ y, D.eval.val (f x) y = F (plug V n.val x y.v) := by
  have i (x : Point H) : V.mem x.v (V.ev X n.val) := a.symm ▸ x.mem
  have l (x) (k : Word V U X n.val x) : ∃ p : Point D.H, ∀ y,
      D.eval.val p y = F (plug V n.val x y.v) := by
    let q : Arrow H G := {
      val y := F (plug V n.val x y.v)
      df := fun y => d (plugD (DF.const _ n.val) (DF.const _ x) y.val (fun _ => rfl))
      times := fun y z => t _ n.lt_next _ _ _ (append k (i y) h) (append k (i z) h)
        (append k (i (y*z)) h) (vertical h k (i y) (i z) (i (y*z))
          (by rw [b,atom_product])) }
    exact D.chars q
  obtain ⟨W,e⟩ := words U X n.val
  obtain ⟨u,_,p⟩ := Guest.family
    (P:=fun x f => ∀ y, D.eval.val f y = F (plug V n.val x y.v)) W (by
      intro _ _ x y j k
      apply IU16410.DP.allG
      exact IU16410.DP.eqG (D.eval.df k.up (DG.read (DF.here _)))
        (d (plugD (DF.const _ n.val) j.up (DG.read (G:=H) (DF.here _)).val
          (fun _ => rfl)))) (fun x k => l x ((e _).mp k))
  let f x := Point.read D.H (V.ev u x)
  have r (x) (k : Word V U X n.val x) (y) :
      D.eval.val (f x) y = F (plug V n.val x y.v) := p x ((e _).mpr k) y
  refine ⟨f,fun x => (DG.read ((DF.const _ u).ev x)).val,?_,r⟩
  intro j q x y z k m o v
  apply D.ext
  intro c
  rw [D.eval.left,r _ k,r _ m,r _ o]
  exact t _ ((V.mem_succ _ _).mpr (.inl q)) _ _ _ (append k (i c) h)
    (append m (i c) h) (append o (i c) h) (horizontal k m o q (h _ (i c)) v)

end FiniteForm
end Interval
end IU1636.Relative
