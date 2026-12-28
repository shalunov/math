import IntervalCarrier1636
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

namespace Multiplication
variable {μ ν : V.obj → V.obj → V.obj}
open scoped Classical
namespace Seed
variable (s : Seed V)

theorem left_task (ij : V.mem i j) (f : ¬ V.atPair s.F i j) :
    s.prod (s.leftP i) (s.ctrlA j) = s.zeroP i := by
  apply ev_ext (s.prodMap (s.leftP_map i) (s.ctrlA_map j)) (s.zeroP_map i)
  intro t ht
  rw [s.prodAt (s.leftP_map i) (s.ctrlA_map j) ht,s.leftP_at _ ht,s.ctrlA_at _ ht,s.zeroP_at _ ht]
  by_cases h : (active V s.F).bit i t
  · have d : ¬ (free V s.F).bit j t := fun n => n ⟨i,h,ij,f⟩
    rw [ite_eq_left h,ite_eq_right d,ite_eq_left h,(s.zero.2 _ s.ha).2]
  rw [ite_eq_right h,ite_eq_right h]
  split
  · exact (s.zero.2 _ s.hz).1
  exact (s.zero.2 _ s.zero.1).1

theorem right_task (ij : V.mem i j) (f : V.atPair s.F i j) :
    s.prod (s.leftP j) (s.ctrlC i) = s.rightP j := by
  apply ev_ext (s.prodMap (s.leftP_map j) (s.ctrlC_map i)) (s.rightP_map j)
  intro t ht
  rw [s.prodAt (s.leftP_map j) (s.ctrlC_map i) ht,s.leftP_at _ ht,s.ctrlC_at _ ht,s.rightP_at _ ht]
  by_cases h : (active V s.F).bit j t
  · have d : (need V s.F).bit i t := Or.inr ⟨j,h,ij,f⟩
    rw [ite_eq_left h,ite_eq_left d,ite_eq_left h]
  rw [ite_eq_right h,ite_eq_right h]
  split
  · exact (s.zero.2 _ s.hz).1
  exact (s.zero.2 _ s.zero.1).1

theorem end_task (i j : V.obj) :
    s.prod (s.ctrlA i) (s.endW j) = s.prod (s.endU j) (s.ctrlT i) := by
  apply ev_ext (s.prodMap (s.ctrlA_map i) (s.endW_map j)) (s.prodMap (s.endU_map j) (s.ctrlT_map i))
  intro t ht
  rw [s.prodAt (s.ctrlA_map i) (s.endW_map j) ht,s.prodAt (s.endU_map j) (s.ctrlT_map i) ht,
    s.ctrlA_at _ ht,s.endW_at _ ht,s.endU_at _ ht,s.ctrlT_at _ ht]
  by_cases p : (free V s.F).bit i t <;> by_cases q : (top V).bit j t <;>
    simp only [p,q,ite_true,ite_false,(s.zero.2 _ s.hz).2,(s.zero.2 _ s.hb).1]

theorem end_task' (hj : V.mem j V.omegaTwo) (ij : V.mem i j) (f : V.atPair s.F i j) :
    s.prod (s.ctrlC i) (s.endW j) = s.prod (s.endU j) (s.ctrlT i) := by
  rw [←s.end_task]
  apply ev_ext (s.prodMap (s.ctrlC_map i) (s.endW_map j)) (s.prodMap (s.ctrlA_map i) (s.endW_map j))
  intro t ht
  rw [s.prodAt (s.ctrlC_map i) (s.endW_map j) ht,s.prodAt (s.ctrlA_map i) (s.endW_map j) ht,
    s.ctrlC_at _ ht,s.endW_at _ ht,s.ctrlA_at _ ht]
  by_cases p : (top V).bit j t
  · have q : (need V s.F).bit i t ↔ (free V s.F).bit i t := by
      change j = π₀ V t at p
      subst j
      exact ⟨fun h => h.elim id (fun r a => incompatible hj a r ⟨ij,f⟩),Or.inl⟩
    simp only [q]
  rw [ite_eq_right p]
  split <;> split <;> simp only [(s.zero.2 _ s.hz).2,(s.zero.2 _ s.zero.1).2]

end Seed
end Multiplication
end Interval
end IU1636.Relative
