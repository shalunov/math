import FoldPlots1636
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
variable {R' : Presentation V B'.H.carrier} {u : V.obj → Point B'.H}
variable {c' : Cover Q' Z A} {op' : Operator B'}

variable (c' : Cover Q' Z A)
theorem window (l : Layout Q' P'' G.id R') (a : Family V Z A) (p : Sample R' Z A u)
    (s : V.sub E c'.J) (f : FiniteSet V E) :
    Sample R' Z A (fun t => partialSum c' B' E t (u t)) := by
  let v t := partialSum c' B' E t (u t)
  have d : InternalFn V (fun t => (v t).v) :=
    fun t => (partialD _ _ (DF.const _ E) t (p.dg t)).val
  refine l.from_cover (α:=fun t => (v t).v) a d (fun _ _ => Point.mem _) c' ?_ ?_
  · intro t h i b n
    have z := (B'.nonzero b _).mp n
    unfold v at z
    rw [partial_get _ _ _ _ _ b] at z
    by_cases e : listed c' E t i
    · obtain ⟨j,y,g⟩ := e
      exact ⟨_,s _ y,g⟩
    exact (z (ite_eq_right e)).elim
  intro β b
  have k := l.at_plot B' a p b
  have z := listed_event c' a f b
  have m := Signal.branch a z k.2.2 (P''.const a G.unit_mem).2.2
  refine ⟨fun t => (d t).ev (b.1 t),
    fun _ h => ev_mem (B'.map _) (b.2.1 _ h),m.congr ?_⟩
  intro t h
  dsimp only [v]
  rw [←B'.at_val (b.2.1 _ h),partial_get _ _ _ _ _ (b.2.1 _ h)]
  split <;> rfl

theorem covering (w : Supported G.id (fun z => (u z).v) c') (b : V.mem t Z) :
    ∃ E, V.sub E c'.J ∧ FiniteSet V E ∧ partialSum c' B' E t (u t) = u t := by
  let S := support V I G.id (u t).v
  obtain ⟨R,r⟩ := V.defineRel S c'.J (fun i j => c'.val j t = i)
    (DP.eq (c'.df (DF.here _) (DF.const _ t)) DF.here1)
  obtain ⟨f,m,h⟩ := select r
    (fun i y => w t b i (support_iff.mp y).1 (support_iff.mp y).2)
  obtain ⟨E,e,d⟩ := image_family (φ:=V.ev f) (fun i => (DF.const _ f).ev i) S
  refine ⟨E,?_,finite_below d (B'.bound _),all _ _ _ ?_⟩
  · intro j a
    obtain ⟨i,y,rfl⟩ := (e _).mp a
    exact ev_mem m y
  intro i y
  exact ⟨_,(e _).mpr ⟨_,y,ev_map m y⟩,h _ y⟩
end Fold
end Interval
end IU1636.Relative
