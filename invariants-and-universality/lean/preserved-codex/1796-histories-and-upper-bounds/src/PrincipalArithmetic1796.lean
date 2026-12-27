import RealSubspace1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {s : ScalarSystem M} {a b c : Radius M} {x y z : MagnitudeCut s}

def Principal (a : Radius M) (x : MagnitudeCut s) :=
  ∀ r, M.mem (frac r) x.obj ↔ Strict a r

theorem Principal.intro (s : ScalarSystem M) (a : Radius M) :
    ∃ x : MagnitudeCut s, Principal a x := by
  obtain ⟨x,k,t⟩ := principal s.coeff.add.1 a
  exact ⟨⟨x,(s.coeff.line _).mpr k⟩,t⟩

theorem Principal.one (s : ScalarSystem M) : Principal (unitRadius M) (1 : MagnitudeCut s) := by
  intro r
  rw [MagnitudeCut.one_obj]
  exact s.coeff.test _

theorem Principal.equal (k : Principal a x) (l : Principal b y) (e : a.le b) (h : b.le a) :
    x = y := by
  have side {x y : MagnitudeCut s} {a b} (k : Principal a x) (l : Principal b y) (e : a.le b) :
      x ≤ y := by
    intro i hi
    obtain ⟨r,rfl⟩ := (s.coeff.add.1 _).mp (((s.coeff.line _).mp y.valid).sub _ hi)
    exact (k _).mpr (((l _).mp hi).left e)
  exact val_unique (side k l e) (side l k h)

theorem Principal.add (k : Principal a x) (l : Principal b y) (h : a.sum b c) :
    Principal c (x+y) := by
  have g := s.coeff.add
  intro r
  constructor
  · intro p
    obtain ⟨i,j,v,u,w,o,q⟩ := (g.2.2 _ _ x.valid y.valid r).mp p
    exact q.left (((k _).mp u).sum ((l _).mp w) h o).1
  intro p
  obtain ⟨t,v,u,j,e⟩ := factor_between p
  obtain ⟨i,ai⟩ := times_exists t a
  obtain ⟨w,bw⟩ := times_exists t b
  obtain ⟨z,d⟩ := radius_sum_exists i w
  exact (g.2.2 _ _ x.valid y.valid _).mpr ⟨_,_,_,
    (k _).mpr ((Times.one a).swap.increasing ai.swap u),
    (l _).mpr ((Times.one b).swap.increasing bw.swap u),d,e.left (distribute_factor ai bw j h d)⟩

theorem Principal.mul {T U} (m : Tables M s.Q T U)
    (k : Principal a x) (l : Principal b y) (h : Times a b c) : Principal c (x*y) := by
  have g := s.coeff.times
  intro r
  constructor
  · intro p
    obtain ⟨i,j,v,u,w,o,q⟩ := (g.2.2 _ _ x.valid y.valid r).mp p
    exact q.left (((k _).mp u).mul ((l _).mp w) h o).1
  intro p
  obtain ⟨t,v,u,j,e⟩ := factor_between p
  obtain ⟨α,β,o',g',m'⟩ := m.square_small u
  obtain ⟨i,ai⟩ := times_exists α a
  obtain ⟨w,bw⟩ := times_exists α b
  obtain ⟨z,d⟩ := times_exists i w
  exact (g.2.2 _ _ x.valid y.valid _).mpr ⟨_,_,_,
    (k _).mpr ((Times.one a).swap.increasing ai.swap o'),
    (l _).mpr ((Times.one b).swap.increasing bw.swap o'),d,
    e.left ((Times.mix ai bw g' h d).monotone j m'.1 (radius_self _))⟩

end IU1796.History
