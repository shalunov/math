import IU862NativeRationalOuterApprox

/-! Cancellation of bounded numerical cuts and positive closed subsets
of positive Borel sets for the actual same-model measure. -/

open IU16410 IU823FO IU882 Classical
noncomputable section

namespace IU862.Native.Arithmetic
open IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6000000
set_option maxRecDepth 6500

theorem cut_left_scale_mono {A L R : M.obj} (a : M.mem A (NumberCuts M))
    (l : M.mem L (NumberCuts M)) (r : M.mem R (NumberCuts M)) (h : M.sub L R) :
    M.sub (CutMul M A L) (CutMul M A R) := by
  intro x hx
  have d := qCode_read (((numerical_cut_spec _).mp (cutMul_mem a l)).1 x hx)
  have h' : cutHas (CutMul M A L) (qRead M x) := by rwa [cutHas,d]
  obtain ⟨p,q,hp,hq,t⟩ := (cutMul_has a l (qRead M x)).mp h'
  have w := (cutMul_has a r (qRead M x)).mpr ⟨p,q,hp,h _ hq,t⟩
  rwa [cutHas,d] at w

theorem cut_rat_bounded_no_absorption {A : M.obj} (a : M.mem A (NumberCuts M))
    {b : QPos M} (bounded : M.sub A (RationalCut M b)) (p : QPos M) :
    ¬ M.sub (CutAdd M A (RationalCut M p)) A := by
  intro h
  let k := qDiv (qOne M) b
  have k' := rationalCut_mem k
  have upper := cut_left_scale_mono k' a (rationalCut_mem b) bounded
  rw [cut_mul_rational,rationalCut_congr (q_mul_div_cancel _ _)] at upper
  have bad := cut_left_scale_mono k' (cutAdd_mem a (rationalCut_mem p)) a h
  rw [cut_left_distrib k' a (rationalCut_mem p),cut_mul_rational] at bad
  exact cut_not_absorb_positive (cutMul_mem k' a) upper (qMul k p) bad

theorem cut_gap_reserve {L R : M.obj} (l : M.mem L (NumberCuts M))
    (r : M.mem R (NumberCuts M)) {p : QPos M} (inL : cutHas L p) (outR : ¬ cutHas R p) :
    ∃ e : QPos M, M.sub (CutAdd M R (RationalCut M e)) L := by
  obtain ⟨q,hq,pq⟩ := numerical_cut_round l inL
  let e := qSub q p pq
  have exactSum : QEq (qAdd p e) q := qEq_trans (q_add_comm p e) (q_sub_add q p pq)
  have below (a : QPos M) (ha : cutHas R a) : QLt a p := by
    rcases q_trichotomy a p with h|h|h
    · exact h
    · exact (outR ((numerical_cut_congr r h).mp ha)).elim
    · exact (outR (numerical_cut_down r ha h)).elim
  refine ⟨e,?_⟩
  intro x hx
  have d := qCode_read (((numerical_cut_spec _).mp (cutAdd_mem r (rationalCut_mem e))).1 x hx)
  have h' : cutHas (CutAdd M R (RationalCut M e)) (qRead M x) := by rwa [cutHas,d]
  have g : QLt (qRead M x) q := by
    rcases (cutAdd_has r (rationalCut_mem e) (qRead M x)).mp h' with h|h|⟨a,b,ha,hb,ab⟩
    · exact qLt_trans (below _ h) pq
    · have k : QLt (qRead M x) (qAdd p e) :=
        qLt_trans ((rationalCut_has _ _).mp h) (q_lt_add_right p e)
      exact (qEq_lt_right exactSum).mp k
    · have sa := (q_add_lt_right b).mpr (below _ ha)
      have sb := (q_add_lt_left p).mpr ((rationalCut_has _ _).mp hb)
      exact (qEq_lt_right exactSum).mp (qLt_trans ab (qLt_trans sa sb))
  have result := numerical_cut_down l hq g
  rwa [cutHas,d] at result

theorem bounded_cut_cancel (L R T : M.obj) (l : M.mem L (NumberCuts M))
    (r : M.mem R (NumberCuts M)) (t : M.mem T (NumberCuts M))
    (_ : M.sub L (CutOne M)) (br : M.sub R (CutOne M)) (bt : M.sub T (CutOne M))
    (h : M.sub (CutAdd M L T) (CutAdd M R T)) : M.sub L R := by
  intro x hx
  by_cases yes : M.mem x R
  · exact yes
  have d := qCode_read (((numerical_cut_spec _).mp l).1 x hx)
  have inL : cutHas L (qRead M x) := by rwa [cutHas,d]
  have outR : ¬ cutHas R (qRead M x) := by rwa [cutHas,d]
  obtain ⟨e,reserve⟩ := cut_gap_reserve l r inL outR
  have e' := rationalCut_mem e
  have lift := cut_add_mono (cutAdd_mem r e') t l t reserve (fun _ a => a)
  rw [cut_add_assoc r e' t,cutAdd_comm e' t,← cut_add_assoc r t e'] at lift
  have cap := cut_add_mono r t (cutOne_mem M) (cutOne_mem M) br bt
  change M.sub (CutAdd M R T) (CutAdd M (RationalCut M (qOne M)) (RationalCut M (qOne M))) at cap
  rw [cut_add_rational] at cap
  exact (cut_rat_bounded_no_absorption (cutAdd_mem r t) cap e
    (fun i hi => h i (lift i hi))).elim


end IU862.Native.Arithmetic
