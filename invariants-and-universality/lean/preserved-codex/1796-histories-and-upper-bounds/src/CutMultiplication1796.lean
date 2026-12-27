import SignedMoments1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {Q R f g w x y z : M.obj} {a b c : Radius M}

theorem RealOp.times_switch (a' : RealOp M Q R g Times) (l : CutLine M Q R)
    (hx : M.mem x R) (hy : M.mem y R) (hz : M.mem z R) :
    joinVal M g (joinVal M g x y) z = joinVal M g (joinVal M g x z) y := by
  have side (y z) (h : M.mem y R) (t : M.mem z R) :
      M.sub (joinVal M g (joinVal M g x y) z) (joinVal M g (joinVal M g x z) y) := by
    intro i hi
    obtain ⟨u,rfl⟩ := (a'.1 _).mp (((l _).mp (a'.closed (a'.closed hx h) t)).sub _ hi)
    obtain ⟨r,s,b,r1,s1,j,k⟩ := (a'.2.2 _ _ (a'.closed hx h) t u).mp hi
    obtain ⟨v,d,c,p,q,o,n⟩ := (a'.2.2 _ _ hx h r).mp r1
    obtain ⟨A,e⟩ := times_exists v s
    obtain ⟨B,m⟩ := times_exists c s
    have z' := Times.mix o (Times.one s).swap e (Times.one d).swap m
    exact (a'.2.2 _ _ (a'.closed hx t) h _).mpr
      ⟨A,d,B,a'.times_at l hx t p s1 e,q,z',k.left (m.monotone j n.1 (radius_self _))⟩
  exact M.laws.ext _ _ (fun _ => ⟨side _ _ hy hz _,side _ _ hz hy _⟩)

theorem RealOp.times_le (m : RealOp M Q R g Times) (l : CutLine M Q R)
    (hx : M.mem x R) (hy : M.mem y R) (hz : M.mem z R) (s : M.sub y z) :
    M.sub (joinVal M g x y) (joinVal M g x z) := by
  intro i hi
  obtain ⟨r,rfl⟩ := (m.1 _).mp (((l _).mp (m.closed hx hy)).sub _ hi)
  obtain ⟨v,t,u,h,k,o,j⟩ := (m.2.2 _ _ hx hy r).mp hi
  exact (m.2.2 _ _ hx hz r).mpr ⟨v,t,u,h,s _ k,o,j⟩

theorem Coefficients.one_mul (m : Coefficients M Q R f g w) (hx : M.mem x R) :
    joinVal M g w x = x := by
  have h := (m.line _).mp hx
  have l := m.times
  apply M.laws.ext
  intro i
  constructor
  · intro hi
    obtain ⟨u,rfl⟩ := (l.1 _).mp (((m.line _).mp (l.closed m.one hx)).sub _ hi)
    obtain ⟨v,t,b,h1,h2,q,k⟩ := (l.2.2 _ _ m.one hx _).mp hi
    exact h.upper _ _ (le_radius ((Times.one t).monotone q ((m.test _).mp h1).1 (radius_self _)) k.1) h2
  intro hi
  obtain ⟨u,rfl⟩ := (l.1 _).mp (h.sub _ hi)
  obtain ⟨b,j,k⟩ := h.round _ hi
  obtain ⟨t,v,d,p,q⟩ := factor_between j
  exact (l.2.2 _ _ m.one hx u).mpr ⟨_,_,_,(m.test _).mpr d,k,p,q⟩

theorem Times.unit_cancel (u : Times (reciprocal a) a b) :
    (unitRadius M).le b ∧ b.le (unitRadius M) := by
  obtain ⟨k,h⟩ := times_exists a b
  have z := Times.cancel_both u h
  exact ⟨(Times.one a).swap.le_of_mul h z.1,h.le_of_mul (Times.one a).swap z.2⟩

end IU1796.History
