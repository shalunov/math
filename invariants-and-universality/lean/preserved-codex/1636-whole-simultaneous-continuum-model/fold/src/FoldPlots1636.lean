import FoldInternal1636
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

variable (op' : Operator B') (c' : Cover Q' Z A)

theorem sample_signal (h : Law P'') (l : Layout Q' P'' G.id R')
    (a : Family V Z A) (p : Sample R' Z A u) (s : V.sub E c'.J) (f : FiniteSet V E) :
    Signal V Z A P''.K (fun t => P''.put (valueAt op' c' u E t).v) := by
  apply induct (measurableD op' c' P'' (u:=u) p.1) _ _ s f
  · intro i _
    refine (constant a (V.mem i (P''.put G.id))).congr ?_
    intro t _
    simp only [valueAt,none,op'.toArrow.one];rfl
  intro Y j _ w _ _ ih
  have r : Sample P'' Z A (valueAt op' c' u Y) :=
    ⟨fun t => (valueD op' c' (u:=u) p.1 (DF.const _ Y) t).val,fun _ _ => Point.mem _,ih⟩
  have b := l.at_plot B' a p (c'.plot j)
  have z := h.mul a r b
  have e := listed_event c' a w (c'.plot j)
  refine (Signal.branch a e r.2.2 z.2.2).congr ?_
  intro t m
  dsimp only [valueAt]
  split
  · rename_i d
    rw [duplicate _ _ _ d]
  rename_i d
  rw [fresh _ _ _ d,op'.times,op'.atom _ ((c'.plot j).2.1 _ m)]

theorem partial_plot (h : Law P'') (l : Layout Q' P'' G.id R')
    (a : Family V Z A) (p : Sample R' Z A u) (s : V.sub E c'.J) (f : FiniteSet V E) :
    Sample P'' Z A (valueAt op' c' u E) :=
  ⟨fun t => (valueD op' c' (u:=u) p.1 (DF.const _ E) t).val,fun _ _ => Point.mem _,
    sample_signal op' c' h l a p s f⟩
end Fold
end Interval
end IU1636.Relative
