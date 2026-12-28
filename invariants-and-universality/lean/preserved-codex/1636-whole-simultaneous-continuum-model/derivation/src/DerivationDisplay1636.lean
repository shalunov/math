import DerivationLower1636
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
namespace Derivation
open Multiplication Language Expansion
open IU16410 (Sets GroupCode Point)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj → V.obj} {v : V.obj}

abbrev op (V : ZFCModel.{0}) (M x y : V.obj) := V.ev M (V.ordered x y)

def Display (V : ZFCModel.{0}) (X P o I M : V.obj) :=
  Conjugation.Record V (V.ordered X P) ∧
  V.mem o X ∧ V.Map I X X ∧ (∀ x, V.mem x X → op V P o x = x ∧ op V P x o = x ∧
    op V P (V.ev I x) x = o ∧ op V P x (V.ev I x) = o) ∧
  (∀ x y, V.mem x X → V.mem y X → op V P x y = op V P y x) ∧
  V.Map M (sq V X) X ∧ Bracket V.toSets X o (op V P) (op V M)

theorem aligned {P : V.obj} (p : Table V.toSets X P) (m : Table V.toSets X M) :
    Bracket V.toSets X o (op V P) (op V M) ↔
    Bracket V.toSets X o (V.productAt P) (V.productAt M) := by
  have e (x y) (a : V.mem x X) (b : V.mem y X) :
      op V P x y = V.productAt P x y := ev_map (table_map.mp p) (pair_mem a b)
  have f (x y) (a : V.mem x X) (b : V.mem y X) :
      op V M x y = V.productAt M x y := ev_map (table_map.mp m) (pair_mem a b)
  refine and_congr (forall_congr' fun x => imp_congr_ctx Iff.rfl fun h => ?_)
    (forall_congr' fun x => forall_congr' fun y => forall_congr' fun z =>
      imp_congr_ctx Iff.rfl fun a => imp_congr_ctx Iff.rfl fun b =>
        imp_congr_ctx Iff.rfl fun c => ?_)
  · rw [f _ _ h h]
  rw [e _ _ b c,e _ _ a b,f _ _ b c,f _ _ a b,f _ _ a c,
    f _ _ a (field_closed p b c),f _ _ (field_closed p a b) c,
    e _ _ (field_closed m a b) (field_closed m a c),e _ _ (field_closed m a c) (field_closed m b c),
    f _ _ a (field_closed m b c),f _ _ (field_closed m a b) c,f _ _ b (field_closed m a c),
    e _ _ (field_closed m (field_closed m a b) c) (field_closed m b (field_closed m a c))]

theorem displayed {P : V.obj} :
    Display V X P o I M ↔ Lie V.toSets X P o I M := by
  constructor
  · rintro ⟨s,h,j,r,w,u,l⟩
    have a := s.1
    have t := from_semi a
    rw [obj,π₀_pair,π₁_pair] at t
    have p := table_map.mp t.1
    have k (x) (b : V.mem x X) := r x b
    unfold op at k w
    have v (x) (b : V.mem x X) := by
      have z := k x b
      rw [ev_map j b,ev_map p (pair_mem h b),ev_map p (pair_mem b h),
        ev_map p (pair_mem (j.2 x b).1 b),ev_map p (pair_mem b (j.2 x b).1)] at z
      exact z
    have m := table_map.mpr u
    refine ⟨⟨t.1,j,h,t.2.2,fun x b => ⟨(v x b).1,(v x b).2.1⟩,fun x b => (v x b).2.2⟩,
      ?_,m,(aligned t.1 m).mp l⟩
    intro x y a b
    exact (ev_map p (pair_mem a b)).symm.trans ((w x y a b).trans (ev_map p (pair_mem b a)))
  intro t
  have p := table_map.mp t.1.1
  have a := t.1.2.2.1
  have i := t.1.2.1
  refine ⟨Conjugation.record (Conjugation.group t.1),a,i,?_,?_,table_map.mp t.2.2.1,
    (aligned t.1.1 t.2.2.1).mpr t.2.2.2⟩
  · intro x b
    unfold op
    rw [ev_map i b,ev_map p (pair_mem a b),ev_map p (pair_mem b a),
      ev_map p (pair_mem (i.2 x b).1 b),ev_map p (pair_mem b (i.2 x b).1)]
    exact ⟨(t.1.2.2.2.2.1 x b).1,(t.1.2.2.2.2.1 x b).2,t.1.2.2.2.2.2 x b⟩
  intro x y a b
  exact (ev_map p (pair_mem a b)).trans ((t.2.1 x y a b).trans (ev_map p (pair_mem b a)).symm)

end Derivation
end Interval
end IU1636.Relative
