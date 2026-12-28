import FoldWindows1636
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

theorem Operator.measurable (op' : Operator B') (h : Law P'') (l : Layout Q' P'' G.id R')
    (a : Family V Z A) (p : Sample R' Z A u) :
    Sample P'' Z A (fun t => op'.val (u t)) := by
  obtain ⟨c,w⟩ := l.support a p
  obtain ⟨F,s⟩ := subsets c.small
  refine ⟨fun t => (op'.df (p.dg t)).val,fun _ _ => Point.mem _,?_⟩
  intro i b
  let ψ (E t) := partialSum c B' E t (u t) = u t ∧ V.mem i (P''.put (valueAt op' c u E t).v)
  have d : Internal2 V ψ := by
    intro _ _ _ _ y t
    have e := partialD c B' y t (p.dg t)
    exact (IU16410.DP.eqG e (p.dg t)).both (DP.mem (DF.const _ _) (P''.encode (op'.df e).val))
  have r (E) (k : V.mem E F) : Event V Z A (ψ E) := by
    obtain ⟨j,g⟩ := (s.iff E).mp k
    have e := window c l a p j g
    have z := partial_plot op' c h l a p j g
    exact a.both ((R'.equal_plot a e p).congr
      fun _ _ => ⟨fun w => Point.ext w,congrArg Point.v⟩) (z.2.2 _ b)
  refine (a.some s.low d r).congr ?_
  intro t m
  dsimp only [ψ,valueAt]
  constructor
  · rintro ⟨_,_,j,v⟩
    rwa [j] at v
  obtain ⟨E,e,f,g⟩ := covering c w m
  exact fun v => ⟨_,(s.iff _).mpr ⟨e,f⟩,g,by rw [g];exact v⟩
end Fold
end Interval
end IU1636.Relative
