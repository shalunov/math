import DilationChoice1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {Q T U n k f : M.obj} {a b x y : Radius M}

/-- The row of powers at an internal offset is obtained by multiplication
    by the power at the offset. -/
theorem Tables.shift (e : Tables M Q T U) (p : NatOffset M n f)
    (hk : M.mem k M.omega) (h : raised M U a n = frac b)
    (u : raised M U a k = frac x) (v : raised M U a (M.app f k) = frac y) : Times b x y := by
  let A := M.app U (frac a)
  have aux : ∀ i, M.mem i M.omega → ∃ j r s, M.atPair f i j ∧ M.atPair A i r ∧ M.atPair A j s ∧
      ProductEntry M T (frac b) r s := by
    have z := M.laws.infinity.1.1
    have hn := (p.map.2 _ z).1
    rw [p.start] at hn
    have sf := (p.map.2 _ z).2
    rw [p.start] at sf
    refine M.induct (push f (push A (push T (M.env (frac b))))) (fun d =>
      ∃ j r s, M.atPair (d 1) (d 0) j ∧ M.atPair (d 2) (d 0) r ∧ M.atPair (d 2) j s ∧
        ProductEntry M (d 3) (d 4) r s) (by unfold ProductEntry; sets16410)
      ⟨_,_,_,sf,e.pair z (e.zero a),e.pair hn h,e.mul_iff.mpr (Times.one b).swap⟩ ?_
    rintro i hi ⟨j,r,s,d,g,l,m⟩
    have hj := (p.map.2 _ hi).1
    have eq := map_at p.map (x := i) (y := j) d
    subst j
    obtain ⟨r',w⟩ := e.value a hi
    obtain ⟨s',o⟩ := e.value a hj
    have er : frac r' = r := w.symm.trans (map_at (e.pow.row e.base a) g)
    have es : frac s' = s := o.symm.trans (map_at (e.pow.row e.base a) l)
    subst r s
    have si := M.laws.infinity.1.2 _ hi
    have sj := M.laws.infinity.1.2 _ hj
    obtain ⟨R,w'⟩ := e.value a si
    obtain ⟨S,o'⟩ := e.value a sj
    have f' := (p.map.2 _ si).2
    rw [p.step _ hi] at f'
    exact ⟨_,_,_,f',e.pair si w',e.pair sj o',e.mul_iff.mpr
      ((e.mul_iff.mp m).reorder (e.pow.step e.base hi w w') (e.pow.step e.base hj o o'))⟩
  obtain ⟨j,r,s,d,g,l,m⟩ := aux k hk
  have eq := map_at p.map d
  subst j
  have er : frac x = r := u.symm.trans (map_at (e.pow.row e.base a) g)
  have es : frac y = s := v.symm.trans (map_at (e.pow.row e.base a) l)
  subst r s
  exact e.mul_iff.mp m

end IU1796.History
