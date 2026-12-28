import SparseLaw1636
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

theorem Sample.dg (h : Sample P'' Z A u') {x : 𝒳 → V.obj} (a : DF 𝒞 x) :
    DG 𝒞 (fun z => u' (x z)) := h.1 a

namespace Layout
variable (B' : Sum G I) {R' : Presentation V B'.H.carrier} (l : Layout Q' P'' G.id R')
include l

theorem addition (p : Law P'') {u v : V.obj → Point B'.H}
    (a : Family V Z A) (x : Sample R' Z A u) (y : Sample R' Z A v) :
    Sample R' Z A (fun t => u t * v t) := by
  obtain ⟨c,b⟩ := l.support a x
  obtain ⟨d,e⟩ := l.support a y
  have f : InternalFn V (fun t => (u t * v t).v) := fun t => ((x.dg t).mul (y.dg t)).val
  refine l.from_cover a f (fun _ _ => Point.mem _) (c.both d) ?_ ?_
  · intro t h i j n
    apply c.hits
    by_cases k : V.ev (u t).v i ≠ G.id
    · exact .inl (b _ h _ j k)
    refine .inr (e _ h _ j ?_)
    apply (B'.nonzero j _).mpr
    have m := (B'.nonzero j _).mp n
    rw [B'.times j,not_not.mp (mt (B'.nonzero j _).mpr k),one_mul] at m
    exact m
  intro β w
  have r := p.mul a (l.at_plot B' a x w) (l.at_plot B' a y w)
  refine plot_congr _ r (fun t => (f t).ev (w.1 t)) ?_
  intro t h
  dsimp only
  rw [←B'.times (w.2.1 _ h),B'.at_val (w.2.1 _ h)]

theorem inverse (p : Law P'') {u : V.obj → Point B'.H}
    (a : Family V Z A) (x : Sample R' Z A u) :
    Sample R' Z A (fun t => (u t)⁻¹) := by
  obtain ⟨c,b⟩ := l.support a x
  have f : InternalFn V (fun t => ((u t)⁻¹).v) := fun t => (x.dg t).inv.val
  refine l.from_cover a f (fun _ _ => Point.mem _) c ?_ ?_
  · intro t h i j n
    apply b _ h _ j
    apply (B'.nonzero j _).mpr
    have m := (B'.nonzero j _).mp n
    rw [B'.inverse j] at m
    exact fun e => m (by rw [e,inv_one])
  intro β w
  have r := p.inv a (l.at_plot B' a x w)
  refine plot_congr _ r (fun t => (f t).ev (w.1 t)) ?_
  intro t h
  dsimp only
  rw [←B'.inverse (w.2.1 _ h),B'.at_val (w.2.1 _ h)]

theorem law (p : Law P'') : Law R' :=
  ⟨fun a x y => l.addition B' p a x y,fun a x => l.inverse B' p a x⟩
end Layout
end Sparse
end Interval
end IU1636.Relative
