import CutMultiplication1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {Q R f g w x y z : M.obj} {a b c : Radius M}

theorem UpperCut.excludes (h : UpperCut M Q x) (q : Fractions M Q) (n : x ≠ Q) :
    ∃ a, ¬M.mem (frac a) x := by
  apply Classical.byContradiction
  intro k
  apply n
  refine M.laws.ext _ _ (fun u => ⟨h.sub _,fun v => ?_⟩)
  obtain ⟨r,rfl⟩ := (q _).mp v
  exact Classical.byContradiction (fun t => k ⟨r,t⟩)

theorem inverse_cut (q : Fractions M Q) (h : UpperCut M Q x) (nx : x ≠ Q) :
    ∃ y, UpperCut M Q y ∧ ∀ r : Radius M, M.mem (frac r) y ↔
      ∃ a, Strict (reciprocal a) r ∧ ¬M.mem (frac a) x := by
  obtain ⟨L,c⟩ := M.cut Q (M.env x) (fun v => ∃ n d t,
    v 0 = M.ordered d n ∧ t = M.ordered n d ∧ ¬M.mem t (v 1)) (by sets16410)
  have p (b : Radius M) : M.mem (frac b) L ↔ ¬M.mem (frac (reciprocal b)) x := by
    rw [c,and_iff_right (q.has _)]
    constructor
    · rintro ⟨n,d,_,k,rfl,no⟩
      obtain ⟨rfl,rfl⟩ := ordered_inj k
      exact no
    exact fun no => ⟨_,_,_,rfl,rfl,no⟩
  obtain ⟨a,n⟩ := h.excludes q nx
  obtain ⟨y,v,t⟩ := round_bounds q (L := L) (fun _ j => ((c _).mp j).1)
    ⟨reciprocal a,(p _).mpr n⟩
  refine ⟨y,v,fun r => (t _).trans ?_⟩
  exact ⟨fun ⟨b,k,d⟩ => ⟨reciprocal b,k,(p _).mp d⟩,fun ⟨b,k,d⟩ => ⟨_,k,(p _).mpr d⟩⟩

theorem Coefficients.inverse (m : Coefficients M Q R f g w) (hx : M.mem x R) (nx : x ≠ Q) :
    ∃ y, M.mem y R ∧ joinVal M g y x = w := by
  have l := m.times
  have cut := (m.line _).mp hx
  obtain ⟨y,h,r⟩ := inverse_cut l.1 cut nx
  have hy := (m.line _).mpr h
  refine ⟨y,hy,M.laws.ext _ _ (fun i => ⟨?_,?_⟩)⟩
  · intro hi
    obtain ⟨t,rfl⟩ := (l.1 _).mp (((m.line _).mp (l.closed hy hx)).sub _ hi)
    obtain ⟨u,b,v,h1,h2,w',k⟩ := (l.2.2 _ _ hy hx t).mp hi
    obtain ⟨a,d,no⟩ := (r _).mp h1
    obtain ⟨s,p⟩ := times_exists (reciprocal a) a
    have le := (radius_le_total a b).resolve_right (fun j => no (cut.upper _ _ j h2))
    exact (m.test _).mpr (k.left (le_radius p.unit_cancel.1 (p.monotone w' d.1 le)))
  intro hi
  obtain ⟨t,rfl⟩ := (l.1 _).mp (((m.line _).mp m.one).sub _ hi)
  obtain ⟨s,lt,k⟩ := ((m.test _).mp hi).between
  obtain ⟨a,b,u,v,no,yes,p1,p2,le⟩ := uniform_product l.1 cut nx lt
  obtain ⟨d,o⟩ := times_exists (reciprocal a) b
  obtain ⟨e,j⟩ := times_exists b v
  have cv := le_radius ((Times.one _).monotone p1.swap (radius_self _) (radius_self _)) le
  have low := k.left (le_radius (o.monotone j.swap cv (radius_self _)) (Times.cancel p2 j))
  obtain ⟨f',w',v',d',t'⟩ := factor_between low
  obtain ⟨α,u'⟩ := times_exists f' (reciprocal a)
  have z := Times.mix o (Times.one f').swap u'.swap (Times.one b).swap d'.swap
  have high := (Times.one (reciprocal a)).swap.increasing u'.swap v'
  exact (l.2.2 _ _ hy hx t).mpr ⟨α,b,w',(r _).mpr ⟨a,high,no⟩,yes,z,t'⟩

end IU1796.History
