import ConjugationSubgroup1636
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
namespace Conjugation
open Multiplication Language
open IU16410 (Sets GroupCode Point)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj} {v : V.obj}

namespace Part
variable {G : GroupCode V}

theorem present (s : Part G Y) :
    ∃ M I, GroupOn V.toSets Y M (silent V (grid V) G.id) I ∧ Represents V Y M (prod G) ∧
      ∀ x, V.mem x Y → V.app I x = inv G x := by
  obtain ⟨M,m⟩ := tabulate (powerBin (Expansion.binary (ternary G) _) _) s.pm
  obtain ⟨I,w,p⟩ := V.func Y Y (inv G)
    (powerBin (Expansion.binary (ternary G) V.one) (grid V) (DF.input V) (DF.input V))
    (fun _ t => s.im t)
  have i (x) (a : V.mem x Y) := (ev_map w a).symm.trans (p _ a)
  refine ⟨M,I,⟨m.table,w,s.unit,((m.semi ⟨_,s.unit⟩).mpr s.assoc).2.2,?_,?_⟩,m,i⟩
  · intro x a
    rw [m.same s.unit a,m.same a s.unit]
    constructor
    · apply s.by_point (s.pm s.unit a) a
      intro j t
      rw [s.pt_prod t s.unit a,s.pt_unit t,one_mul]
    apply s.by_point (s.pm a s.unit) a
    intro j t
    rw [s.pt_prod t a s.unit,s.pt_unit t,mul_one]
  intro x a
  rw [i _ a,m.same (s.im a) a,m.same a (s.im a)]
  constructor
  · apply s.by_point (s.pm (s.im a) a) s.unit
    intro j t
    rw [s.pt_prod t (s.im a) a,s.pt_inv t a,s.pt_unit t,inv_mul_cancel]
  apply s.by_point (s.pm a (s.im a)) s.unit
  intro j t
  rw [s.pt_prod t a (s.im a),s.pt_inv t a,s.pt_unit t,mul_inv_cancel]

theorem written (s : Part G Y) (h : Models G E) :
    ∃ M I, Book V.toSets Y M (silent V (grid V) G.id) I E ∧ Represents V Y M (prod G) := by
  obtain ⟨M,I,g,m,i⟩ := s.present
  obtain ⟨H,d⟩ := Expansion.make_chart (Expansion.internal (ternary G) _) s.closure
  refine ⟨M,I,⟨g,H,d.chart,?_,?_⟩,m⟩
  · intro x y a b
    refine ⟨(d.atSlot (two_tags V).1 a b).trans (m.same a b).symm,?_⟩
    rw [d.atSlot (two_tags V).2.1 a b,i _ a]
    apply s.by_point (s.closure _ (two_tags V).2.1 a b) (s.im a)
    intro j t
    rw [s.pt_inv t a]
    apply Point.ext
    exact (powerVal (Expansion.binary (ternary G) _) (closed G _ (two_tags V).2.1)
      (s.inside _ a) (s.inside _ b) t).trans (inverseAt G (s.pt t a).mem _)
  apply (equations (fun _ l _ _ a b => d.atSlot l a b)).mpr
  exact Equations.subpower s.inside (fun _ t => silent_at G.unit_mem t)
    (fun k l _ _ a b _ t => powerVal (Expansion.binary (ternary G) k) (closed G k l)
      (s.inside _ a) (s.inside _ b) t) h

end Part

end Conjugation
end Interval
end IU1636.Relative
