import FoldTotal1636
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

structure Operator (B : Sparse.Sum G I) extends Arrow B.H G where
  atom : ∀ i, V.mem i I → ∀ x, val (B.atom i x) = x

theorem operator (B' : Sparse.Sum G I) (u : Abelian G) : Nonempty (Operator B') := by
  have live (x : Point B'.H) : Defined (Acc B') x := by
    obtain ⟨f,h⟩ := viable _ u (bound_sub B' x) (B'.bound x)
    exact ⟨_,_,h,rfl⟩
  have s : Single (Acc B') := by
    rintro y ⟨_,h,rfl⟩
    exact (arrow _ h).one
  obtain ⟨f,m,h⟩ := Plane.total (accD _) (sum_plane _ u) s live
  let q := Arrow.ofMap m
  have a (x) : Acc B' x (q.val x) := by
    have b := h x
    rw [ev_map m.1 x.mem] at b
    change Acc B' x (Point.read G (q.val x).v) at b
    rwa [Point.read_v] at b
  refine ⟨⟨q,?_⟩⟩
  intro i b x
  obtain ⟨k,e⟩ := viable B' u (S:=V.singleton i)
    (fun j l => ((V.singleton_iff_mem j i).mp l).symm ▸ b) (finite_single V i)
  refine (sum_eq _ (a _) e ?_).trans (e.2 i ((V.singleton_iff_mem i i).mpr rfl) x)
  intro j w
  obtain ⟨v,n⟩ := support_iff.mp w
  rw [B'.atom_val _ _ v] at n
  exact (V.singleton_iff_mem _ _).mpr (Classical.byContradiction fun c => n (ite_eq_right c))

theorem unique {q r : Arrow B'.H H}
    (e : ∀ i, V.mem i I → ∀ y, q.val (B'.atom i y) = r.val (B'.atom i y))
    (x : Point B'.H) : q.val x = r.val x :=
  agree _ (fun _ h => e _ (bound_sub _ x _ h)) (B'.bound x) x (fun _ h => h)
end Fold
end Interval
end IU1636.Relative
