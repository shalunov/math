import ConjugationGenerate1636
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

namespace Source
variable {G : GroupCode V} (s : Source G)

variable {s : Source G}

theorem first_eq (c : Part G Y) (h : s.Has Y) (hi : V.mem i V.omegaTwo) (hj : V.mem j V.omegaTwo)
    (ij : V.mem i j) (f : ¬V.atPair s.F i j) :
    prod G (s.pLine.row i) (s.dLine.row j) = prod G (s.dLine.row j) (s.pLine.row i) := by
  have a := h.p _ hi
  have b := h.d _ hj
  apply c.by_point (c.pm a b) (c.pm b a)
  intro t u
  rw [c.pt_prod u a b,c.pt_prod u b a,s.pLine.value c a u,s.dLine.value c b u]
  exact s.first_task ij f t

theorem second_eq (c : Part G Y) (h : s.Has Y) (hi : V.mem i V.omegaTwo) (hj : V.mem j V.omegaTwo)
    (ij : V.mem i j) (f : V.atPair s.F i j) :
    prod G (s.qLine.row j) (s.dLine.row i) = prod G (s.dLine.row i) (s.rLine.row j) ∧
    prod G (s.wLine.row j) (s.dLine.row i) = prod G (s.dLine.row i) (s.wLine.row j) := by
  have a := h.q _ hj
  have b := h.d _ hi
  have p := h.w _ hj
  have e := h.r _ hj
  constructor
  · apply c.by_point (c.pm a b) (c.pm b e)
    intro t u
    rw [c.pt_prod u a b,c.pt_prod u b e,s.qLine.value c a u,s.dLine.value c b u,s.rLine.value c e u]
    exact s.second_task ij f t
  apply c.by_point (c.pm p b) (c.pm b p)
  intro t u
  rw [c.pt_prod u p b,c.pt_prod u b p,s.wLine.value c p u,s.dLine.value c b u]
  exact s.third_task hj ij f t

theorem observe (c : Part G Y) (h : s.Has Y) (hk : V.mem k V.omegaTwo) (jk : V.mem j k)
    (ij : V.mem i j) (u : Uniform V s.F i j k) :
    Test (V:=V) (prod G) (s.pLine.row i) (s.nLine.row i) (s.qLine.row j)
      (s.rLine.row j) (s.wLine.row k) := by
  have hj := (inf_two V).1.1.1 _ hk _ jk
  have hi := (inf_two V).1.1.1 _ hj _ ij
  have p := h.p _ hi
  have n := h.n _ hi
  have w := h.w _ hk
  have q := h.q _ hj
  have r := h.r _ hj
  have l := c.pm p w
  have m := c.pm l n
  have read (t) (v : V.mem t (grid V)) : c.pt v m = s.obs i k t := by
    rw [c.pt_prod v l n,c.pt_prod v p w,s.pLine.value c p v,s.nLine.value c n v,s.wLine.value c w v]
    rfl
  refine ⟨c.by_point (c.pm m p) l ?_,c.by_point (c.pm m q) (c.pm q w) ?_,?_⟩
  · intro t v
    rw [c.pt_prod v m p,c.pt_prod v p w,read _ v,s.pLine.value c p v,s.wLine.value c w v]
    exact s.first_obs _ _ _
  · intro t v
    rw [c.pt_prod v m q,c.pt_prod v q w,read _ v,s.qLine.value c q v,s.wLine.value c w v]
    exact s.second_obs hk jk ij u t
  intro e
  obtain ⟨t,v,z⟩ := s.last_obs hk jk ij u
  have b : c.pt v (c.pm m r) = c.pt v (c.pm r w) := Point.ext (congrArg (fun x => V.ev x t) e)
  rw [c.pt_prod v m r,c.pt_prod v r w,read _ v,s.rLine.value c r v,s.wLine.value c w v] at b
  exact z b

end Source
end Conjugation
end Interval
end IU1636.Relative
