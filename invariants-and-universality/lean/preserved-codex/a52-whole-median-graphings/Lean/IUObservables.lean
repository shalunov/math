import IUCharts
/-!
Measurability of the actual mass, depth, gain, weighted correction and
admissibility functions of the original proof on the indexed components.
-/
noncomputable section
open scoped Classical
open SimpleGraph GH Finset MedianCore
namespace IUMedian
universe u
variable {X : Type u} {G : SimpleGraph X}
open Weiss MeasureTheory
open scoped ENat
variable [MeasurableSpace X]
variable [StandardBorelSpace X]

namespace Setup
variable (P : Setup G) (A : P.Input) {v w : Nodes G} {h k : Sides G}

theorem mass_m (mv : Track v) (mh : TestSide h) :
    Measurable (fun t => (P.data A (fiber t)).mass (v t) (h t)) := by
  let w := fun (t : Tip G) (u : V (fiber t)) =>
    if u ∈ (h t).val then A.wt (v t).val u.val else 0
  refine sum_codes P.B.point (fun t => P.support A (v t)) w
    (fun t z _ => P.B.point_onto t z) ?_ ?_ ?_
  · intro i j
    exact (borel_equal.pull (P.B.point_m i) (P.B.point_m j)).congr (fun _ => Subtype.val_inj)
  · intro i
    exact (A.mb.pull mv (P.B.point_m i)).congr fun _ => (P.support_mem A _ _).symm
  · intro i
    exact Measurable.ite (mh _ (P.B.point_m i)) (A.mw.comp
      (Measurable.prodMk mv (P.B.point_m i))) measurable_const

theorem depth_m (mv : Track v) (mh : TestSide h) :
    Measurable (fun t => (P.wall (fiber t)).depth (v t) (h t)) := by
  let E (t : Tip G) (n : ℕ) := ∃ z : V (fiber t), z ∉ (h t).val ∧ d (v t) z = n
  have m (n) : MeasurableSet {t | E t n} := by
    refine P.B.someNode (p:=fun t z => z ∉ (h t).val ∧ d (v t) z = n) ?_
    intro u mu
    exact (mh u mu).not.and (measurableSet_eq_fun (P.B.d_meas mv mu) measurable_const)
  exact measurable_find (p:=E) (fun t => (P.wall (fiber t)).outside_distance (v t) (h t)) m

theorem realDepth (mv : Track v) (mh : TestSide h) :
    Measurable (fun t => ((P.wall (fiber t)).depth (v t) (h t) : ℝ)) :=
  (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp (P.depth_m mv mh)

theorem nd_m (mv : Track v) (mh : TestSide h) :
    Measurable (fun t => (P.wall (fiber t)).cube.nd (v t) (h t)) := by
  change Measurable (fun t => ((P.wall (fiber t)).depth (v t) (h t) : ℝ) / P.span)
  exact (P.realDepth mv mh).div_const _

omit [StandardBorelSpace X] in
theorem clip_m {f : Tip G → ℝ} (m : Measurable f) :
    Measurable (fun t => clip (f t)) :=
  (m.max measurable_const).min measurable_const

theorem gain_m (mv : Track v) (mh : TestSide h) :
    Measurable (fun t => (P.data A (fiber t)).gain (v t) (h t)) := by
  have m := P.mass_m A mv mh
  have e := clip_m (measurable_const (a:=(5:ℝ)) |>.sub (m.const_mul (10:ℝ)))
  exact (e.const_mul (((3*P.span : ℕ)) : ℝ)).sub (P.realDepth mv mh)

theorem summand (mv : Track v) (mh : TestSide h) :
    Measurable (fun t => weight ((P.wall (fiber t)).cube.nd (v t) (h t))
      ((P.data A (fiber t)).mass (v t) (h t))) := by
  have a := clip_m ((measurable_const (a:=(2:ℝ))).sub (P.nd_m mv mh))
  have b := clip_m ((measurable_const (a:=(7:ℝ))).sub ((P.mass_m A mv mh).const_mul (20:ℝ)))
  exact a.mul b

def family (P : Setup G) (v : Nodes G) (h : Sides G) (t : Tip G) :=
  ((P.wall (fiber t)).sides (v t) (3*P.span)).filter (fun k => h t ≤ k)

theorem family_m (mv : Track v) (mh : TestSide h) (mk : TestSide k) :
    Borel (fun t => k t ∈ P.family v h t) := by
  have q : Borel (fun t => (P.wall (fiber t)).depth (v t) (k t) ≤ 3 * P.span) :=
    measurableSet_le (P.depth_m mv mk) measurable_const
  refine (((mk v mv).and q).and (P.B.angle mh mk)).congr ?_
  intro t
  rw [family,mem_filter,Walls.mem_sides]
  rfl

theorem test_m (mv : Track v) (mh : TestSide h) :
    Measurable (fun t => (P.data A (fiber t)).test (v t) (h t)) := by
  let a (t : Tip G) (k : H (fiber t)) := weight ((P.wall (fiber t)).cube.nd (v t) k)
    ((P.data A (fiber t)).mass (v t) k)
  have m := sum_codes P.edgeSide (P.family v h) a (fun t k _ => P.edgeSide_onto t k)
    (fun i j => P.B.side_eq (P.edgeSide_m i) (P.edgeSide_m j))
    (fun i => P.family_m mv mh (P.edgeSide_m i))
    (fun i => P.summand A mv (P.edgeSide_m i))
  exact (P.nd_m mv mh).sub (m.const_mul (125 * P.delta))

theorem admissible_m (mv : Track v) (mw : Track w) :
    Borel (fun t => (P.data A (fiber t)).admissible (v t) (w t)) := by
  unfold Cube.Rows.admissible
  apply P.everySide
  intro k mk
  exact (mk w mw).imp (Borel.imp (measurableSet_lt (P.mass_m A mw mk) measurable_const)
    (measurableSet_le measurable_const (P.test_m A mv mk)))

end Setup
end IUMedian
