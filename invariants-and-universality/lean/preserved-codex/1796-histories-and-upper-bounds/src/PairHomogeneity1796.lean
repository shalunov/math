import ExponentProduct1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {Q R T U p f g P B x y z : M.obj} {a b c r s t : Radius M}

theorem RealOp.distribute (m : RealOp M Q R g Times) (a' : RealOp M Q R f Radius.sum)
    (l : CutLine M Q R) (hx : M.mem x R) (hy : M.mem y R) (hz : M.mem z R) :
    joinVal M g x (joinVal M f y z) = joinVal M f (joinVal M g x y) (joinVal M g x z) := by
  have y' := m.closed hx hy
  have z' := m.closed hx hz
  apply M.laws.ext
  intro i
  constructor
  · intro v
    obtain ⟨r,rfl⟩ := (m.1 _).mp (((l _).mp (m.closed hx (a'.closed hy hz))).sub _ v)
    obtain ⟨u,t,c,hu,ht,k,b⟩ := (m.2.2 _ _ hx (a'.closed hy hz) r).mp v
    have h : Inflates M y (joinVal M g x y) u := fun _ _ o j => m.times_at l hx hy hu j o
    have d : Inflates M z (joinVal M g x z) u := fun _ _ o j => m.times_at l hx hz hu j o
    exact ((l _).mp (a'.closed y' z')).upper _ _ b.1 (h.plus d a' hy hz y' z' _ _ k ht)
  intro v
  obtain ⟨r,rfl⟩ := (m.1 _).mp (((l _).mp (a'.closed y' z')).sub _ v)
  obtain ⟨i,j,u,hi,hj,o,k⟩ := (a'.2.2 _ _ y' z' r).mp v
  obtain ⟨w,b,c,hw,hb,p,q⟩ := (m.2.2 _ _ hx hy i).mp hi
  obtain ⟨d,e,a,hd,he,p',q'⟩ := (m.2.2 _ _ hx hz j).mp hj
  have pick : ∃ t, t.le w ∧ t.le d ∧ M.mem (frac t) x := by
    rcases radius_le_total w d with g'|g'
    · exact ⟨w,radius_self _,g',hw⟩
    · exact ⟨d,g',radius_self _,hd⟩
  obtain ⟨t,tw,td,ht⟩ := pick
  obtain ⟨b1,l1⟩ := times_exists (reciprocal t) i
  obtain ⟨b2,l2⟩ := times_exists (reciprocal t) j
  obtain ⟨b3,l3⟩ := times_exists (reciprocal t) u
  obtain ⟨b4,l4⟩ := radius_sum_exists b1 b2
  obtain ⟨b5,l5⟩ := times_exists t b3
  have v1 : b.le b1 := by
    obtain ⟨s,w1⟩ := times_exists t b
    exact w1.divide l1 (le_radius (w1.monotone p tw (radius_self _)) q.1)
  have v2 : e.le b2 := by
    obtain ⟨s,w1⟩ := times_exists t e
    exact w1.divide l2 (le_radius (w1.monotone p' td (radius_self _)) q'.1)
  have sum := a'.sum_at l hy hz (((l _).mp hy).upper _ _ v1 hb) (((l _).mp hz).upper _ _ v2 he) l4
  exact (m.2.2 _ _ hx (a'.closed hy hz) r).mpr
    ⟨_,_,_,ht,((l _).mp (a'.closed hy hz)).upper _ _ (distribute_factor l1 l2 l3 o l4) sum,
      l5,k.left (Times.cancel l3 l5)⟩

theorem Exponent.homogeneous_pair (e : Exponent M Q R T U p f P) (m : RootGraph M R P B)
    (bop : RealOp M Q R g Times) : PairScale M R f g B P := by
  intro u x' y' hu hx hy
  have px := (e.map.2 _ hx).1
  have py := (e.map.2 _ hy).1
  have pu := (e.map.2 _ hu).1
  have sum := e.sum_mem hx hy
  have r := e.sum_mem (bop.closed hu hx) (bop.closed hu hy)
  apply e.injective _ _ (m.1.2 _ r).1 (bop.closed hu (m.1.2 _ sum).1)
  rw [(m.2.1 _ r).1,e.mul bop hu (m.1.2 _ sum).1,(m.2.1 _ sum).1]
  unfold pSum
  rw [e.mul bop hu hx,e.mul bop hu hy,bop.distribute e.add e.line pu px py]

end IU1796.History
