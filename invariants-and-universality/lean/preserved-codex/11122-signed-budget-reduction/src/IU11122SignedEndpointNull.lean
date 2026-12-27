import IU11122SignedRayDifference

set_option maxHeartbeats 16000000
set_option maxRecDepth 5200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {i j k x y b c u v w a d e f g p q r t s n l h o z μ ν η : V.obj}
variable {S X Y Z U H Q T R P J W I : V.obj}
variable {A B C D E F G K L M N₀ : N V}

/-- A rational endpoint has mass zero. We approach A/B from below by
A(m+1)/(B(m+1)+1) in the actual internal ratio pool. -/
theorem signed_principal_null (hs : ∀ y, V.mem y S ↔ SignedCut V y)
    (law : SignedRayLaw V S c η) (sr : SignedQ V r)
    (me : V.mem e c) (he : ∀ y, V.mem y e → Principal V r y) :
    V.app η e = V.empty := by
  by_contra ne
  obtain ⟨m,hm,hit⟩ := (nonempty_reciprocal_iff (law.1.2.2.1 _ me)).mp ne
  obtain ⟨a,b,ha,hb,ab,rise,_⟩ := law.2 _ sr
  have pp := next_pos m
  have pb := next_pos (b*(m+1))
  have small := (times_lt ab pp).trans (plus_incr _ N.one_pos)
  obtain ⟨l,bl⟩ := inverse_ratio ((inside_frac pb).mpr ⟨times_pos ha pp,small⟩)
  have base : a*(m+1)*b+a = a*(b*(m+1)+1) := by ring
  have lt : LessQ V l r := lessQ_iff.mpr ⟨bl.valid.1,sr,
    (bridge_order bl rise.bridge).mpr ((frac_lt pb hb).mpr
      ((plus_incr _ ha).trans_eq base))⟩
  obtain ⟨u,mu,ru,wu⟩ := signed_half_open_weight hs law bl rise.bridge pb hb base
  have sub : V.sub e u := by
    intro t mt
    have h := he t mt
    refine (ru _).mpr ⟨(V.laws.power_spec _ _).mp (law.1.1.1 _ me) _ mt,
      (h _).mpr lt,fun k => signed_irr sr (lessQ_iff.mp ((h _).mp k)).2.2⟩
  have mem := ((wu _).mp (measure_mono law.1 me mu sub _ hit)).2
  have bad := (frac_lt (A := 1) (C := a) hm (times_pos pb hb)).mp mem
  rw [one_mul] at bad
  have lo := (times_lt (plus_incr m N.one_pos) ha)
  rw [mul_comm m,mul_comm (m+1)] at lo
  have large := mul_le_mul_of_nonneg_left (ge_one hb) pb.le
  rw [mul_one] at large
  exact bad.not_ge ((lo.trans small).le.trans large)

/-- Removing the right endpoint leaves the charge unchanged, including
for duplicated fraction codes at either endpoint. -/
theorem signed_open_weight (hs : ∀ y, V.mem y S ↔ SignedCut V y)
    (law : SignedRayLaw V S c η)
    (bl : Bridge V l (frac A B)) (br : Bridge V r (frac C D))
    (hb : 0 < B) (hd : 0 < D) (eq : A*D + K = C*B)
    (me : V.mem e c) (he : ∀ y, V.mem y e ↔ V.mem y S ∧ OpenTest V l r y) :
    Weight K (B*D) (V.app η e) := by
  obtain ⟨u,mu,hu,wu⟩ := signed_half_open_weight hs law bl br hb hd eq
  have sub : V.sub e u := by
    intro t mt
    obtain ⟨st,ml,w,lt,n⟩ := (he _).mp mt
    obtain ⟨sw,_,ord⟩ := lessQ_iff.mp lt
    exact (hu _).mpr ⟨st,ml,fun m => n (((hs _).mp st).2.2.2 _ _ sw m ord)⟩
  obtain ⟨p,dp⟩ := difference V.laws u e
  have mp := law.1.1.2.2.1 _ _ _ mu me dp
  have nul : V.app η p = V.empty := by
    apply signed_principal_null hs law br.valid.1 mp
    intro t mt
    obtain ⟨tu,ne⟩ := (dp _).mp mt
    obtain ⟨st,ml,n⟩ := (hu _).mp tu
    have cut := (hs _).mp st
    intro q
    exact ⟨fun m => lessQ_iff.mpr ⟨(cut.2.2.1 _ m).1,br.valid.1,
      signed_cross cut m br.valid.1 n⟩,fun lt =>
      Classical.byContradiction fun no => ne ((he _).mpr ⟨st,ml,q,lt,no⟩)⟩
  have eq' : V.app η e = V.app η u := V.laws.ext _ _ fun q =>
    ⟨measure_mono law.1 me mu sub q,measure_le_off_patch law.1 mu me mp nul
      (fun t _ no mt => Classical.byContradiction fun n => no ((dp _).mpr ⟨mt,n⟩)) q⟩
  rwa [eq']

end
end IU11122
