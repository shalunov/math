import IntervalControl1636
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

theorem same (hk : V.mem k V.omegaTwo) (jk : V.mem j k) (ij : V.mem i j)
    (h : Uniform V s.F i j k) :
    s.prod (s.leftP i) (s.endU k) = s.prod (s.leftP j) (s.endU k) := by
  apply ev_ext (s.prodMap (s.leftP_map i) (s.endU_map k)) (s.prodMap (s.leftP_map j) (s.endU_map k))
  intro t ht
  rw [s.prodAt (s.leftP_map i) (s.endU_map k) ht,s.prodAt (s.leftP_map j) (s.endU_map k) ht,
    s.leftP_at _ ht,s.leftP_at _ ht,s.endU_at _ ht]
  by_cases p : (top V).bit k t
  · have q : (active V s.F).bit i t ↔ (active V s.F).bit j t := by
      change k = π₀ V t at p
      subst k
      exact (ends hk jk ij h).2 _
    simp only [q]
  rw [ite_eq_right p]
  split <;> split <;> simp only [(s.zero.2 _ s.ha).2,(s.zero.2 _ s.zero.1).2]

theorem different (hk : V.mem k V.omegaTwo) (jk : V.mem j k) (ij : V.mem i j)
    (h : Uniform V s.F i j k) :
    s.prod (s.zeroP i) (s.endW k) ≠ s.prod (s.rightP j) (s.endW k) := by
  have hi := (inf_two V).1.1.1 _ ((inf_two V).1.1.1 _ hk _ jk) _ ij
  have ht := pair_mem hk hi
  have u := ends hk jk ij h
  have a : (active V s.F).bit i (V.ordered k i) := by
    simpa only [active,π₀_pair,π₁_pair] using u.1
  have b : (active V s.F).bit j (V.ordered k i) := by
    simpa only [active,π₀_pair,π₁_pair] using (u.2 _).mp u.1
  have e : (top V).bit k (V.ordered k i) := (π₀_pair V k i).symm
  intro w
  have z := congrArg (fun x => V.ev x (V.ordered k i)) w
  rw [s.prodAt (s.zeroP_map i) (s.endW_map k) ht,s.prodAt (s.rightP_map j) (s.endW_map k) ht,
    s.zeroP_at _ ht,s.rightP_at _ ht,s.endW_at _ ht,ite_eq_left a,ite_eq_left b,ite_eq_left e,
    (s.zero.2 _ s.hb).1] at z
  exact s.nz z.symm

end Seed
end Multiplication
end Interval
end IU1636.Relative
