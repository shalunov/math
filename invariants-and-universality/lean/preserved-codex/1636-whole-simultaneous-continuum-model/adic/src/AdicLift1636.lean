import AdicLimits1636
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
namespace Adic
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
variable {F : Factorial V} {B : Sparse.Sum G I} {P : Presentation V I}
  {Q : Presentation V B.H.carrier} {C : Cube G V.omega} {W : Presentation V C.H.carrier}
open Heisenberg (BorelSet)
variable {r : Restriction (Threads F C) H}

namespace Completion
variable (L : Completion F P₁)

def lift (g : Abelian G) (t : Envelope.Tower H G F) : Arrow H L.H where
  val x := L.limit (t.val x)
  df := by
    intro _ _ α x
    exact L.limitD (φ:=fun z => t.val (α z))
      (fun _ => fun i => t.df (DG.const _ _) i) (fun i => t.df x.up.up i)
  times := by
    intro x y
    apply L.ext
    intro i
    have e (x : Point H) := L.reduction (φ:=t.val x)
      (fun i => t.df (DG.const _ x) i) (t.agree x) i
    exact Cong.trans g (e (x*y)) (Cong.trans g (t.times x y i)
      (Cong.trans g (Cong.times g (e x).symm (e y).symm) (L.times _ _ _).symm))

theorem lift_back (g : Abelian G) (h : Abelian H) (t : Envelope.Tower H G F)
    (x : Point H) (i : V.N) : Cong (F.val i) x (t.out.val (L.val ((L.lift g t).val x) i)) :=
  Cong.trans h (t.back _ _) (Cong.map t.out (L.reduction (φ:=t.val x)
    (fun i => t.df (DG.const _ x) i) (t.agree x) i).symm)

def diagonal (g : Abelian G) : Arrow G L.H :=
  L.lift g ⟨BorelFunctions.idArrow _,fun x _ => x,fun x _ => x,fun _ _ => Cong.refl _ _,
    fun _ _ _ => Cong.refl _ _,fun _ _ => Cong.refl _ _⟩

theorem value (g : Abelian G) (x : Point G) (i : V.N) :
    Cong (F.val i) (L.val ((L.diagonal g).val x) i) x :=
  L.reduction (φ:=fun _ => x) (fun _ => DG.const _ _) (fun _ => Cong.refl _ _) _

theorem diagonal_plot (d : Data P₁) : Regular P₁ L.Q (L.diagonal d.abelian).val := by
  intro Z A x a h
  exact L.limit_plot (φ:=fun t _ => x t) a (fun _ => fun _ => DG.const _ _)
    (fun t _ => h.dg t) (fun _ _ => Cong.refl _ _) (fun _ => h)
end Completion

theorem sparse_lift (h : Abelian H) (b : V.AtMost H.carrier I)
    (u : Envelope.Rich H G) (L : Completion (G:=B.H) F Q) :
    ∃ (p : Arrow H L.H) (q : Arrow B.H H),
      ∀ x i, Cong (F.val i) x (q.val (L.val (p.val x) i)) := by
  obtain ⟨r⟩ := Envelope.section_of_sum B h u b
  obtain ⟨t⟩ := Envelope.tower h B.abelian F r
  exact ⟨L.lift B.abelian t,t.out,L.lift_back B.abelian h t⟩

end Adic
end Interval
end IU1636.Relative
