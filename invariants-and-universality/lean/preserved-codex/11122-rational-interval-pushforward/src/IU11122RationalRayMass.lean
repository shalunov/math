import IU11122DyadicInterpolation

set_option maxHeartbeats 6500000
set_option maxRecDepth 3000
open IU16410 IU16410.ZFCModel IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j x b μ d S c F ν e t : V.obj}
variable {A B C D : N V}
variable (P : BinaryPushforward V j x b μ d S c F ν)
include P

/-- A member of the lower-ray mass cannot lie strictly above its
rational endpoint. Test against an intervening dyadic lower ray. -/
theorem rational_mass_bound (pB : 0 < B) (pD : 0 < D)
    (me : V.mem e c) (he : ClosedLower V S A.val B.val e)
    (mem : V.mem (frac C D) (V.app ν e)) : C*B ≤ A*D := by
  have sub : V.sub e S := fun y m => ((closed_lower_iff.mp he y).mp m).1
  have one := measure_mono P.prob me P.prob.1.2.1 sub _ mem
  have top := (inside_frac pD).mp ((P.prob.2.2.2.2.1 _).mp one)
  apply le_of_not_gt
  intro lt
  obtain ⟨n,i,small,lo,hi⟩ := rational_interpolate P pB pD lt top.2.le
  obtain ⟨t,_,mt,ht,_,_,_,wt⟩ := P.cumulative n i small.le
  have st := rational_lower_sub P pB (P.eval.dy.pos n) lo.le he ht
  have m := measure_mono P.prob me mt st _ mem
  exact hi.not_gt ((frac_lt (A := C) (C := i) pD (P.eval.dy.pos n)).mp ((wt _).mp m).2)

/-- Roundedness of the actual mass cut turns the weak upper bound
into a strict membership test. The other direction uses a dyadic
strictly above the tested fraction and below the endpoint. -/
theorem rational_ray_weight (pD : 0 < D) (top : A ≤ D)
    (me : V.mem e c) (he : ClosedLower V S A.val D.val e) :
    Weight A D (V.app ν e) := by
  intro q
  constructor
  · intro m
    have cut := P.prob.2.2.1 _ me
    obtain ⟨pq,r,mr,qr⟩ := cut.2.1 _ m
    refine ⟨pq,?_⟩
    obtain ⟨u,v,_,pv,rfl⟩ := read_pos pq
    obtain ⟨s,t,_,pt,rfl⟩ := read_pos (cut.2.1 _ mr).1
    have bound := rational_mass_bound P pD pt me he mr
    apply (frac_lt (A := u) (C := A) pv pD).mpr
    apply (times_iff pt).mp
    calc
      _ = u*t*D := by ring
      _ < s*v*D := times_lt ((frac_lt pv pt).mp qr) pD
      _ = s*D*v := by ring
      _ ≤ A*t*v := mul_le_mul_of_nonneg_right bound pv.le
      _ = _ := by ring
  rintro ⟨pq,lt⟩
  obtain ⟨u,v,pu,pv,rfl⟩ := read_pos pq
  obtain ⟨n,i,small,lo,hi⟩ := rational_interpolate P pv pD
    ((frac_lt (A := u) (C := A) pv pD).mp lt) top
  obtain ⟨t,_,mt,ht,_,_,_,wt⟩ := P.cumulative n i small.le
  have st := rational_lower_sub P (P.eval.dy.pos n) pD hi.le ht he
  exact measure_mono P.prob mt me st _ ((wt _).mpr ⟨positive pu pv,
    (frac_lt (A := u) (C := i) pv (P.eval.dy.pos n)).mpr lo⟩)

/-- Closed lower ray on the same S, with its original binary preimage. -/
theorem rational_closed_lower (a D : N V) (pD : 0 < D) (top : a ≤ D) :
    ∃ e t, V.mem e c ∧ ClosedLower V S a.val D.val e ∧
      V.mem t b ∧ Pre V.toSets x F e t ∧ V.app ν e = V.app μ t ∧
      Weight a D (V.app ν e) := by
  obtain ⟨e,me,he⟩ := closed_lower_event P.rays a D
  obtain ⟨t,mt,pre⟩ := P.measurable.2 _ me
  exact ⟨e,t,me,he,mt,pre,P.push _ _ me mt pre,rational_ray_weight P pD top me he⟩

theorem rational_ray_ends (D : N V) (pD : 0 < D) :
    (∃ e, V.mem e c ∧ ClosedLower V S (0 : N V).val D.val e ∧ V.app ν e = V.empty) ∧
    (∃ e, V.mem e c ∧ ClosedLower V S D.val D.val e ∧ UnitOne V.toSets (V.app ν e)) := by
  obtain ⟨u,_,mu,hu,_,_,_,wu⟩ := rational_closed_lower P 0 D pD pD.le
  obtain ⟨v,_,mv,hv,_,_,_,wv⟩ := rational_closed_lower P D D pD le_rfl
  exact ⟨⟨u,mu,hu,weight_zero pD wu⟩,⟨v,mv,hv,weight_unit pD wv⟩⟩

end
end IU11122
