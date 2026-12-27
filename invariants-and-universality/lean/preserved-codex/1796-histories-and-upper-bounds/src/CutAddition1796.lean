import ExpandedSum1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {Q R f x y z t : M.obj} {i j k : Radius M}

theorem RealOp.sum_at (a : RealOp M Q R f Radius.sum) (c : CutLine M Q R)
    (hx : M.mem x R) (hy : M.mem y R) (p : M.mem (frac i) x) (q : M.mem (frac j) y)
    (r : i.sum j k) : M.mem (frac k) (joinVal M f x y) := by
  obtain ⟨i',l,v⟩ := ((c _).mp hx).round _ p
  obtain ⟨j',s,w⟩ := ((c _).mp hy).round _ q
  obtain ⟨m,o⟩ := radius_sum_exists i' j'
  exact (a.2.2 _ _ hx hy k).mpr ⟨_,_,_,v,w,o,l.sum s o r⟩

theorem RealOp.add_le (a : RealOp M Q R f Radius.sum) (c : CutLine M Q R)
    (hx : M.mem x R) (hy : M.mem y R) (hz : M.mem z R) (ht : M.mem t R)
    (s : M.sub x z) (l : M.sub y t) : M.sub (joinVal M f x y) (joinVal M f z t) := by
  intro b h
  obtain ⟨u,rfl⟩ := (a.1 _).mp (((c _).mp (a.closed hx hy)).sub _ h)
  obtain ⟨i,j,k,v,w,r,n⟩ := (a.2.2 _ _ hx hy u).mp h
  exact (a.2.2 _ _ hz ht _).mpr ⟨i,j,k,s _ v,l _ w,r,n⟩

theorem RealOp.add_comm (a : RealOp M Q R f Radius.sum) (c : CutLine M Q R)
    (hx : M.mem x R) (hy : M.mem y R) : joinVal M f x y = joinVal M f y x := by
  have one (x y) (h : M.mem x R) (t : M.mem y R) :
      M.sub (joinVal M f x y) (joinVal M f y x) := by
    intro b hb
    obtain ⟨u,rfl⟩ := (a.1 _).mp (((c _).mp (a.closed h t)).sub _ hb)
    obtain ⟨i,j,k,v,w,r,n⟩ := (a.2.2 _ _ h t u).mp hb
    exact (a.2.2 _ _ t h _).mpr ⟨j,i,k,w,v,reverse_sum r,n⟩
  exact M.laws.ext _ _ (fun _ => ⟨one _ _ hx hy _,one _ _ hy hx _⟩)

theorem RealOp.add_zero (a : RealOp M Q R f Radius.sum) (c : CutLine M Q R)
    (hx : M.mem x R) : joinVal M f x Q = x := by
  rw [a.add_comm c hx ((c _).mpr (zero_cut a.1)),a.add_zero_left c hx]

theorem RealOp.add_switch (a : RealOp M Q R f Radius.sum) (c : CutLine M Q R)
    (hx : M.mem x R) (hy : M.mem y R) (hz : M.mem z R) :
    joinVal M f (joinVal M f x y) z = joinVal M f (joinVal M f x z) y := by
  have one (y z) (h : M.mem y R) (t : M.mem z R) :
      M.sub (joinVal M f (joinVal M f x y) z) (joinVal M f (joinVal M f x z) y) := by
    intro b hb
    obtain ⟨u,rfl⟩ := (a.1 _).mp (((c _).mp (a.closed (a.closed hx h) t)).sub _ hb)
    obtain ⟨i,j,k,v,w,r,n⟩ := (a.2.2 _ _ (a.closed hx h) t u).mp hb
    obtain ⟨l,m,d,h1,h2,h3,h4⟩ := (a.2.2 _ _ hx h i).mp v
    obtain ⟨s,b',p⟩ := ((c _).mp t).round _ w
    obtain ⟨e,g⟩ := radius_sum_exists d s
    obtain ⟨o,f'⟩ := radius_sum_exists l s
    exact (a.2.2 _ _ (a.closed hx t) h _).mpr
      ⟨o,m,e,a.sum_at c hx t h1 p f',h2,radius_switch h3 f' g,n.left (h4.sum b' g r).1⟩
  exact M.laws.ext _ _ (fun _ => ⟨one _ _ hy hz _,one _ _ hz hy _⟩)

theorem RealOp.add_mix (a : RealOp M Q R f Radius.sum) (c : CutLine M Q R)
    (hx : M.mem x R) (hy : M.mem y R) (hz : M.mem z R) (ht : M.mem t R) :
    joinVal M f (joinVal M f x y) (joinVal M f z t) =
      joinVal M f (joinVal M f x z) (joinVal M f y t) := by
  rw [a.add_switch c hx hy (a.closed hz ht),a.add_comm c hx (a.closed hz ht),
    a.add_switch c hz ht hx,a.add_comm c hz hx,
    a.add_comm c (a.closed hx hz) ht,a.add_switch c ht (a.closed hx hz) hy,
    a.add_comm c ht hy,a.add_comm c (a.closed hy ht) (a.closed hx hz)]

end IU1796.History
