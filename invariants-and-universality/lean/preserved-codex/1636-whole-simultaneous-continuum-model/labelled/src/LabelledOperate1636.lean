import LabelledRead1636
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
  {X Y Z A B C D S T R k K o p q r a b f l i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E N u w z n m d e : V.obj}
namespace Labelled
open Quadratic
open Interpolation
open Multiplication Language Expansion
open IU16410 (Sets)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj → V.obj} {v : V.obj}
variable {s : Scalars V} {P Q T' : Space s} {ρ σ : V.obj → V.obj → Prop}
  {u' v' w' : V.obj} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {g : V.obj}
variable {α β : V.obj → V.obj} {γ : V.obj → V.obj → V.obj}
variable {δ : V.obj → V.obj → V.obj} {β' : V.obj → V.obj}
variable {C' : Layout P X Y}
variable {R' : Free P}
variable {lie : Bool} {G': Space s}
variable {D' : Layout Q (Tags V) V.omegaTwo}

variable {η : V.obj → V.obj → V.obj}

theorem Reading.accepted (a : Reading D' G' J f l k r t p γ δ)
    (u : Alphabet V.toSets s.base L) (z : ∀ x, V.mem x U ↔ R'.Relator L E x)
    (d : Legal G' L E lie γ) (b : Basis G' T J f)
    (x : V.mem i J) (y : V.mem j J) :
    Allows R' Q U p lie (V.ev l i) (V.ev l j)
      (δ (V.ev l i) (V.ev l j)) (δ (V.ev l j) (V.ev l i)) := by
  rw [a.decoded x y,a.decoded y x]
  have h := Free.tests u d.toTripleFree d.models z
  have sub : V.sub U P.X := fun _ m => Free.relator_mem ((z _).mp m)
  have v := b.mem x
  have w := b.mem y
  have m := (d.right v).into w
  have n := (d.right w).into v
  refine ⟨a.go.into m,a.terminal v w,pair_map a.go sub m n (h.pair v w),?_,?_⟩
  · intro e
    obtain rfl := ev_inj a.labels a.toMatched.inj x y e
    exact diag_map a.go sub m (h.diag v)
  intro e
  refine ⟨(a.go.add m n).symm.trans ((congrArg (V.ev r) (d.anti e v w)).trans a.go.zero),?_⟩
  intro c
  obtain rfl := ev_inj a.labels a.toMatched.inj x y c
  exact (congrArg (V.ev r) (d.alt e v)).trans a.go.zero

theorem Reading.operate (a : Reading D' G' J f l k r t p γ δ)
    (u : Alphabet V.toSets s.base L) (z : ∀ x, V.mem x U ↔ R'.Relator L E x)
    (d : Legal G' L E lie γ) (b : Aligned G' T J f C)
    (c : ∀ x, V.mem x C ↔ V.mem x G'.X ∧ Annihilates G' γ x)
    (h : Realizes D' η (guarded R' Q U p lie δ)) :
    ∀ ⦃x y⦄, V.mem x G'.X → V.mem y G'.X → V.ev r (γ x y) = η (V.ev r x) (V.ev r y) := by
  refine a.toFrame.operate b.toBasis d.toBilinear h.toBilinear ?_
  intro i j x y
  by_cases m : V.mem i V.omegaTwo
  · have n := ((c _).mp (b.before _ m)).2 _ (b.mem y)
    rw [n.1,a.go.zero,a.early x m,h.killL (ev_mem a.marks x) (a.go.into (b.mem y))]
  by_cases v : V.mem j V.omegaTwo
  · have n := ((c _).mp (b.before _ v)).2 _ (b.mem x)
    rw [n.2,a.go.zero,a.early y v,h.killR (a.go.into (b.mem x)) (ev_mem a.marks y)]
  rw [a.late x m,a.late y v,h.table (ev_mem a.labels x) (ev_mem a.labels y),guarded,
    ite_eq_left (And.intro (a.accepted u z d b.toBasis x y) (a.accepted u z d b.toBasis y x))]
  exact (a.decoded x y).symm

end Labelled
end Interval
end IU1636.Relative
