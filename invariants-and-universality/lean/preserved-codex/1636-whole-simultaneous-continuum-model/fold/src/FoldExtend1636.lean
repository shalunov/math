import FoldPartial1636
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
namespace Fold
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open BorelHosts (Reads Family Event)
open Discrete (Bits Standard constant)
variable {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {α β γ : V.obj → V.obj} {δ : V.obj → V.obj → V.obj}
variable {ρ σ : V.obj → Prop} {ψ : V.obj → V.obj → Prop}
open Charts Sparse Cyclic
open IU16410 (FiniteSet)
open IU16410.Construct (sep sep_df sep_iff)
variable {P' : Presentation V X} {g h : V.obj}
open Exponents
variable {G H D' : GroupCode V} {C' : Cube G I}
variable {x' y' : Point G} {Q' : Presentation V I}
variable {u' v' : V.obj → Point G}
variable {P'' : Presentation V G.carrier}
variable {B' : Sparse.Sum G I}

variable (B' : Sparse.Sum G I)

theorem remove_mul (i) (x y : Point B'.H) :
    remove B' i (x*y) = remove B' i x * remove B' i y := by
  apply B'.ext
  intro j a
  rw [at_remove _ a,B'.times a,B'.times a,at_remove _ a,at_remove _ a]
  split
  · exact (mul_one _).symm
  rfl

def extend (u : Abelian G) (a : V.mem i I) (q : Arrow B'.H G) : Arrow B'.H G where
  val x := q.val (remove B' i x) * B'.get x i
  df := fun t => (q.df (removeD _ _ t)).mul (B'.df t (DF.const _ _))
  times := by
    intro x y
    rw [remove_mul,q.times,B'.times a,mul_assoc,mul_assoc,←mul_assoc (q.val (remove B' i y)),
      u (q.val (remove B' i y)) (B'.get x i),mul_assoc]

theorem pass (u : Abelian G) (a : V.mem i I) (m : Part B' S f) (n : ¬V.mem i S) :
    ∃ g, Part B' (V.adjoin S i) g := by
  apply encode _ (extend B' u a (arrow B' m))
  intro j b x
  change (arrow B' m).val (remove B' i (B'.atom j x)) * B'.get (B'.atom j x) i = _
  rw [remove,B'.at_atom _ _ a]
  rcases (V.adjoin_iff _ _ _).mp b with w|rfl
  · have p : i ≠ j := fun e => n (e.symm ▸ w)
    have z : B'.atom i 1 = 1 := (B'.axis i).one
    rw [ite_eq_right p,z,inv_one,mul_one,mul_one]
    exact m.2 j w x
  rw [ite_eq_left rfl,mul_inv_cancel,Arrow.one,one_mul]

theorem viable (u : Abelian G) (a : V.sub S I) (b : FiniteSet V S) :
    ∃ f, Part B' S f := by
  apply induct (ρ:=fun S => ∃ f, Part B' S f)
    (DP.some (partD _ (DF.input _).up (DF.here _))) _ _ a b
  · exact encode B' ⟨fun _ => 1,fun _ => DG.const _ _,fun _ _ => (one_mul _).symm⟩
      (fun _ h => (V.laws.empty_spec _ h).elim)
  rintro Y i _ _ e h ⟨f,k⟩
  exact pass _ u e k h
end Fold
end Interval
end IU1636.Relative
