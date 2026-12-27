import IU11122SingleOpenCharge

set_option maxHeartbeats 9000000
set_option maxRecDepth 3600
open IU16410 IU16410.ZFCModel IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j x b μ d S c F ν p q r s t i e : V.obj}
variable {A B U K H E G T : V.obj} {a h D : N V}

/-- A failed test at q bounds the weight from above. The larger
rational r is then strictly above the weight, even at zero width. -/
theorem above_interval_weight (pD : 0 < D) (wt : Weight h D t)
    (pq : PosRat V.toSets q) (pr : PosRat V.toSets r)
    (qr : RatLT V.toSets q r) (miss : ¬ V.mem q t) :
    RatLT V.toSets (frac h D) r := by
  obtain ⟨m,n,pm,pn,rfl⟩ := read_pos pq
  obtain ⟨u,v,_,pv,rfl⟩ := read_pos pr
  have le : h*n ≤ m*D := le_of_not_gt fun lt =>
    miss ((wt _).mpr ⟨positive pm pn,(frac_lt (A := m) (C := h) pn pD).mpr lt⟩)
  apply (frac_lt pD pv).mpr
  apply (times_iff pn).mp
  calc
    _ = h*n*v := by ring
    _ ≤ m*D*v := mul_le_mul_of_nonneg_right le pv.le
    _ = m*v*D := by ring
    _ < u*n*D := times_lt ((frac_lt pn pv).mp qr) pD
    _ = _ := by ring

/-- For r = u/v use denominator D(v+1) and add one unit of its
mesh to the right endpoint. The widened width stays strictly below
r since h*v + 1 ≤ u*D and v < v+1. -/
theorem interval_slack (pD : 0 < D) (top : a+h < D)
    (pr : PosRat V.toSets r) (above : RatLT V.toSets (frac h D) r) :
    ∃ L W M : N V, 0 < M ∧ L+W ≤ M ∧ a*M = L*D ∧
      (a+h)*M < (L+W)*D ∧ RatLT V.toSets (frac W M) r := by
  obtain ⟨u,v,_,pv,rfl⟩ := read_pos pr
  let k := v+1
  have pk : 0 < k := next_pos v
  have vk : v < k := plus_incr _ N.one_pos
  have le : h*v+1 ≤ u*D := step_le.mpr ((frac_lt pD pv).mp above)
  refine ⟨a*k,h*k+1,D*k,times_pos pD pk,?_,by ring,?_,?_⟩
  · rw [← add_assoc,← add_mul]
    exact step_le.mpr (times_lt top pk)
  · calc
      _ = ((a+h)*k)*D := by ring
      _ < ((a+h)*k+1)*D := times_lt (plus_incr _ N.one_pos) pD
      _ = _ := by ring
  apply (frac_lt (times_pos pD pk) pv).mpr
  calc
    _ = h*v*k+v := by ring
    _ < h*v*k+k := plus_strict vk _
    _ = (h*v+1)*k := by ring
    _ ≤ u*D*k := mul_le_mul_of_nonneg_right le pk.le
    _ = _ := by ring

end
end IU11122
