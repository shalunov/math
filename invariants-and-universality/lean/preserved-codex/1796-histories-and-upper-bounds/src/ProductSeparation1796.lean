import GeometricGrowth1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {Q R T U p f g P x y : M.obj} {a b c r s t : Radius M}

theorem RealOp.times_at (m : RealOp M Q R g Times) (l : CutLine M Q R)
    (hx : M.mem x R) (hy : M.mem y R) (v : M.mem (frac a) x) (w : M.mem (frac b) y)
    (p : Times a b c) : M.mem (frac c) (joinVal M g x y) := by
  obtain ⟨i,h,k⟩ := ((l _).mp hx).round _ v
  obtain ⟨j,n,d⟩ := ((l _).mp hy).round _ w
  obtain ⟨z,o⟩ := times_exists i j
  exact (m.2.2 _ _ hx hy c).mpr ⟨i,j,z,k,d,o,h.mul n o p⟩

theorem RealOp.times_comm (m : RealOp M Q R g Times) (l : CutLine M Q R)
    (hx : M.mem x R) (hy : M.mem y R) : joinVal M g x y = joinVal M g y x := by
  have side (x y) (h : M.mem x R) (k : M.mem y R) : M.sub (joinVal M g x y) (joinVal M g y x) := by
    intro i hi
    obtain ⟨u,rfl⟩ := (m.1 _).mp (((l _).mp (m.closed h k)).sub _ hi)
    obtain ⟨d,e,w,p,q,o,b⟩ := (m.2.2 _ _ h k u).mp hi
    exact (m.2.2 _ _ k h u).mpr ⟨_,_,_,q,p,o.swap,b⟩
  exact M.laws.ext _ _ (fun _ => ⟨side _ _ hx hy _,side _ _ hy hx _⟩)

theorem Tables.square_small (m : Tables M Q T U) (h : Strict (unitRadius M) t) :
    ∃ v u, Strict (unitRadius M) v ∧ Times v v u ∧ Strict u t := by
  obtain ⟨v,u,k,p,q⟩ := m.dilation (twoRadius M).numNat h
  exact ⟨v,u,k,m.pow.step m.base (unitRadius M).numNat (m.first v) p,q⟩

theorem RealOp.lower_product (m : RealOp M Q R g Times) (l : CutLine M Q R)
    (k : Tables M Q T U) (hx : M.mem x R) (hy : M.mem y R) (h : Strict a b)
    (no : ¬M.mem (frac b) (joinVal M g x y)) :
    ∃ v w z, ¬M.mem (frac v) x ∧ ¬M.mem (frac w) y ∧ Times v w z ∧ Strict a z := by
  have ny : y ≠ Q := by
    intro e
    rw [e,m.zero_right l hx] at no
    exact no (m.1.has _)
  have nx : x ≠ Q := by
    intro e
    rw [m.times_comm l hx hy,e,m.zero_right l hy] at no
    exact no (m.1.has _)
  obtain ⟨u,i,r',p,q⟩ := factor_between h
  obtain ⟨d,v,lt,o,s'⟩ := k.square_small r'
  obtain ⟨x',x0,z1,ex,ex',p1,l1⟩ := scaled_window m.1 ((l _).mp hx) nx lt
  obtain ⟨y',y0,z2,ey,ey',p2,l2⟩ := scaled_window m.1 ((l _).mp hy) ny lt
  obtain ⟨z,j⟩ := times_exists x' y'
  obtain ⟨z',j'⟩ := times_exists z1 z2
  have no' : ¬z.le a := fun f' => no ((m.2.2 _ _ hx hy b).mpr
    ⟨z1,z2,z',l1,l2,j',q.left ((Times.mix p1 p2 o j j').monotone p s'.1 f')⟩)
  exact ⟨x',y',z,fun k' => ex' (((l _).mp hx).upper _ _ ex.1 k'),
    fun k' => ey' (((l _).mp hy).upper _ _ ey.1 k'),j,(radius_le_total _ _).resolve_right no',no'⟩

end IU1796.History
