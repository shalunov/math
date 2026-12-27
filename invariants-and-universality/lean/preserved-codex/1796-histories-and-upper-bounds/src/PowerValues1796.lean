import DilationPass1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {Q T U n : M.obj} {a b c : Radius M}

theorem same_radius (h : frac a = frac b) : a = b := by
  cases a
  cases b
  obtain ⟨rfl,rfl⟩ := ordered_inj h
  rfl

structure Tables (M : ZFCModel.{0}) (Q T U : M.obj) : Prop where
  base : Fractions M Q
  pow : RowPowers M Q T U

variable (e : Tables M Q T U)
include e

theorem Tables.value (a : Radius M) (h : M.mem n M.omega) :
    ∃ b, raised M U a n = frac b := by
  obtain ⟨b,p⟩ := (e.base _).mp ((e.pow.row e.base a).2 _ h).1
  exact ⟨b,p.symm⟩

theorem Tables.zero (a : Radius M) : raised M U a M.empty = frac (unitRadius M) :=
  map_at (e.pow.row e.base a) (e.pow.2.2 _ (e.base.has a)).1

theorem Tables.pair (h : M.mem n M.omega) (p : raised M U a n = frac b) :
    M.atPair (M.app U (frac a)) n (frac b) := by
  have v := ((e.pow.row e.base a).2 _ h).2
  unfold raised at p
  rw [p] at v
  exact v

theorem Tables.compare (l : a.le b) (hn : M.mem n M.omega)
    {x y} (u : raised M U a n = frac x) (v : raised M U b n = frac y) : x.le y := by
  let A := M.app U (frac a)
  let B := M.app U (frac b)
  have m : ∀ i, M.mem i M.omega → ∃ s t, M.atPair A i s ∧ M.atPair B i t ∧ Ground.Below M s t := by
    refine M.induct (push A (M.env B)) (fun z => ∃ s t, M.atPair (z 1) (z 0) s ∧
      M.atPair (z 2) (z 0) t ∧ Ground.Below M s t)
      (by repeat first | apply dBelow | apply D.atPair | apply D.both | apply D.some)
      ⟨_,_,(e.pow.2.2 _ (e.base.has a)).1,(e.pow.2.2 _ (e.base.has b)).1,
        below_iff.mpr (radius_self (unitRadius M))⟩ ?_
    rintro i hi ⟨s,t,hs,ht,k⟩
    obtain ⟨d,p⟩ := e.value a hi
    obtain ⟨f,q⟩ := e.value b hi
    have h := M.laws.infinity.1.2 i hi
    obtain ⟨j,r⟩ := e.value a h
    obtain ⟨w,o⟩ := e.value b h
    have ds : frac d = s := p.symm.trans (map_at (e.pow.row e.base a) hs)
    have ft : frac f = t := q.symm.trans (map_at (e.pow.row e.base b) ht)
    subst s t
    exact ⟨_,_,e.pair h r,e.pair h o,below_iff.mpr
      ((e.pow.step e.base hi p r).monotone (e.pow.step e.base hi q o) l (below_iff.mp k))⟩
  obtain ⟨s,t,hs,ht,k⟩ := m _ hn
  have ds : frac x = s := u.symm.trans (map_at (e.pow.row e.base a) hs)
  have ft : frac y = t := v.symm.trans (map_at (e.pow.row e.base b) ht)
  subst s t
  exact below_iff.mp k

theorem Tables.rise (l : Strict a b) (hn : M.mem n M.omega) (ne : n ≠ M.empty)
    {x y} (u : raised M U a n = frac x) (v : raised M U b n = frac y) : Strict x y := by
  obtain ⟨i,hi,rfl⟩ := (M.pred _ hn).resolve_left ne
  obtain ⟨d,p⟩ := e.value a hi
  obtain ⟨f,q⟩ := e.value b hi
  obtain ⟨s,k⟩ := times_exists b d
  exact ((e.pow.step e.base hi p u).swap.increasing k.swap l).right
    (k.monotone (e.pow.step e.base hi q v) (radius_self _) (e.compare l.1 hi p q))

end IU1796.History
