import PowerProducts1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {Q T U n : M.obj} {a b c x y z : Radius M}

def ProductEntry (M : ZFCModel.{0}) (T x y z : M.obj) :=
  ∃ w, w = M.ordered x y ∧ M.atPair T w z

theorem Tables.mul_iff (e : Tables M Q T U) :
    ProductEntry M T (frac a) (frac b) (frac c) ↔ Times a b c := by
  constructor
  · rintro ⟨_,rfl,h⟩
    exact (e.pow.1 _ _ _).mp h
  · exact fun h => ⟨_,rfl,(e.pow.1 _ _ _).mpr h⟩

theorem Tables.multiply (e : Tables M Q T U) (k : Times a b c) (hn : M.mem n M.omega)
    (i : raised M U a n = frac x) (j : raised M U b n = frac y)
    (l : raised M U c n = frac z) : Times x y z := by
  let A := M.app U (frac a)
  let B := M.app U (frac b)
  let C := M.app U (frac c)
  have m : ∀ r, M.mem r M.omega → ∃ d f g, M.atPair A r d ∧ M.atPair B r f ∧ M.atPair C r g ∧
      ProductEntry M T d f g := by
    refine M.induct (push A (push B (push C (M.env T)))) (fun s => ∃ d f g, M.atPair (s 1) (s 0) d ∧
      M.atPair (s 2) (s 0) f ∧ M.atPair (s 3) (s 0) g ∧ ProductEntry M (s 4) d f g)
      (by unfold ProductEntry; sets16410)
      ⟨_,_,_,(e.pow.2.2 _ (e.base.has a)).1,(e.pow.2.2 _ (e.base.has b)).1,
        (e.pow.2.2 _ (e.base.has c)).1,e.mul_iff.mpr (Times.one _)⟩ ?_
    rintro r hr ⟨d,f,g,p,q,s,o⟩
    obtain ⟨a',u⟩ := e.value a hr
    obtain ⟨b',v⟩ := e.value b hr
    obtain ⟨c',w⟩ := e.value c hr
    have h := M.laws.infinity.1.2 _ hr
    obtain ⟨aa,t⟩ := e.value a h
    obtain ⟨bb,v'⟩ := e.value b h
    obtain ⟨cc,w'⟩ := e.value c h
    have xd : frac a' = d := u.symm.trans (map_at (e.pow.row e.base a) p)
    have yf : frac b' = f := v.symm.trans (map_at (e.pow.row e.base b) q)
    have zg : frac c' = g := w.symm.trans (map_at (e.pow.row e.base c) s)
    subst d f g
    exact ⟨_,_,_,e.pair h t,e.pair h v',e.pair h w',e.mul_iff.mpr
      (k.mix (e.mul_iff.mp o) (e.pow.step e.base hr u t)
        (e.pow.step e.base hr v v') (e.pow.step e.base hr w w'))⟩
  obtain ⟨d,f,g,p,q,s,o⟩ := m _ hn
  have xd : frac x = d := i.symm.trans (map_at (e.pow.row e.base a) p)
  have yf : frac y = f := j.symm.trans (map_at (e.pow.row e.base b) q)
  have zg : frac z = g := l.symm.trans (map_at (e.pow.row e.base c) s)
  subst d f g
  exact e.mul_iff.mp o

end IU1796.History
