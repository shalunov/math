import FoldExtend1636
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

def bounded (S : V.obj) (x : Point B'.H) := V.sub (support V I G.id x.v) S

theorem boundedD {u : 𝒳 → V.obj} {v : 𝒳 → Point B'.H} (a : DF 𝒞 u) (b : DG 𝒞 v) :
    DP 𝒞 (fun z => bounded B' (u z) (v z)) :=
  DP.sub (supportD _ _ _ b.val) a

theorem zero {x : Point B'.H} (k : bounded B' V.empty x) : x = 1 := by
  apply B'.ext
  exact fun _ a => (ext B' x k a (V.laws.empty_spec _)).trans (B'.one a).symm

theorem reduce {x : Point B'.H} (k : bounded B' (V.adjoin S i) x) :
    bounded B' S (remove B' i x) := by
  intro j h
  obtain ⟨p,n⟩ := support_iff.mp h
  have u := (B'.nonzero p _).mp n
  rw [at_remove _ p] at u
  by_cases c : j = i
  · exact (u (ite_eq_left c)).elim
  rw [ite_eq_right c] at u
  exact ((V.adjoin_iff _ _ _).mp (k _ (support_iff.mpr ⟨p,(B'.nonzero p _).mpr u⟩))).resolve_right c

theorem generate {R : Point B'.H → Prop} (d : Definable R) (z : R 1)
    (e : ∀ i, V.mem i S → ∀ x : Point B'.H, R x → ∀ y, R (x * B'.atom i y))
    (s : FiniteSet V S) : ∀ x, bounded B' S x → R x := by
  refine induct (ρ:=fun U => ∀ x, bounded B' U x → R x)
    (IU16410.DP.allG ((boundedD _ (DF.input _).up (DG.read (DF.here _))).imp
      (d (DG.read (DF.here _))))) ?_ ?_ (fun _ h => h) s
  · intro x k
    rwa [zero B' k]
  intro U i _ _ a _ ih x k
  have r := e i a _ (ih _ (reduce _ k)) (B'.get x i)
  rwa [remove,inv_mul_cancel_right] at r

theorem agree {q r : Arrow B'.H H}
    (e : ∀ i, V.mem i S → ∀ y, q.val (B'.atom i y) = r.val (B'.atom i y))
    (s : FiniteSet V S) (x : Point B'.H) (k : bounded B' S x) : q.val x = r.val x := by
  apply generate B' (R:=fun x => q.val x = r.val x) (fun a => IU16410.DP.eqG (q.df a) (r.df a))
    (q.one.trans r.one.symm) _ s x k
  intro i h z a y
  rw [q.times,r.times,a,e _ h]

theorem bound_sub (x : Point B'.H) : V.sub (support V I G.id x.v) I :=
  fun _ h => (support_iff.mp h).1
end Fold
end Interval
end IU1636.Relative
