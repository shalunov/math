import SparseOperations1636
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
namespace Sparse
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open BorelHosts (Reads Family Event)
open Discrete (Bits Standard constant)
variable {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {α β γ : V.obj → V.obj} {δ : V.obj → V.obj → V.obj}
variable {ρ σ : V.obj → Prop} {ψ : V.obj → V.obj → Prop}
open Charts
open IU16410 (FiniteSet)
open IU16410.Construct (sep sep_df sep_iff)
variable {P' : Presentation V X} {g h : V.obj}
open Exponents
variable {G H D' : GroupCode V} {C' : Cube G I}
variable {x' y' : Point G} {Q' : Presentation V I}
variable {u' v' : V.obj → Point G}
variable {P'' : Presentation V G.carrier}

namespace Law
variable (l : Law P'')

theorem read {α : V.obj → V.obj} (m : P''.Plot Z A α) :
    Sample P'' Z A (fun t => Point.read G (α t)) := by
  refine plot_congr _ m (β:=fun t => (Point.read G (α t)).v)
    (fun t => (DG.read (m.1 t)).val) ?_
  intro t h
  exact congrArg Point.v (Point.read_v (G:=G) ⟨_,m.2.1 t h⟩).symm

include l
theorem product (s : Represents P'' R) :
    ∃ M, Table V.toSets R R P''.K P''.K M ∧ ∀ x y : Point G,
      V.productAt M (P''.put x.v) (P''.put y.v) = P''.put (x*y).v := by
  obtain ⟨M,h,e⟩ := s.transport (δ:=fun x y => (Point.read G x * Point.read G y).v) s
    (fun x y => ((DG.read x).mul (DG.read y)).val) (fun _ _ _ _ => Point.mem _)
    (fun a x y => l.mul a (read x) (read y))
  exact ⟨M,h,fun x y => by rw [e _ _ x.mem y.mem,Point.read_v,Point.read_v]⟩

theorem unary (s : Represents P'' R) :
    ∃ J, Discrete.Unary V.toSets R P''.K J ∧
      ∀ x : Point G, V.app J (P''.put x.v) = P''.put (x⁻¹).v := by
  let c (x : V.obj) := ((Point.read G (P''.read x))⁻¹).v
  obtain ⟨J,m,h⟩ := V.func R R (fun x => P''.put (c x))
    (P''.encode (DG.read (P''.decode (DF.input _))).inv.val)
    (fun _ _ => (s _).mpr ⟨_,Point.mem _,rfl⟩)
  have e (x) (b : V.mem x R) : V.app J x = P''.put (c x) :=
    (ev_map m b).symm.trans (h _ b)
  refine ⟨J,⟨m,?_⟩,?_⟩
  · intro Z A f a z b i k
    have u := Discrete.family a
    have w := l.inv u (read (lift_map P'' u s z b))
    refine (w.2.2 i k).congr ?_
    intro t g
    dsimp only
    rw [e _ (z.2 _ g).1,ev_map z g]
  intro x
  rw [e _ ((s _).mpr ⟨_,x.mem,rfl⟩)];unfold c;rw [P''.left _ x.mem,Point.read_v]

end Law
end Sparse
end Interval
end IU1636.Relative
