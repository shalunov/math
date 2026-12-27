import IU8101PHead
open IU16410 IU823FO IU8111 Classical
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
open IU862.Native.Bridge
noncomputable section
namespace IU8101.FO.Probability
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 4200000
set_option maxRecDepth 6100

variable {L : M.obj}

def BelowInverse (M : Model.{u}) (L x : M.obj) :=
  ∃ t, M.mem t (PositiveQ M) ∧ ¬ M.mem t L ∧ QLt (qMul (qRead M x) (qRead M t)) (qOne M)

def reciprocal (M : Model.{u}) (L : M.obj) := Chart.part M (PositiveQ M) (BelowInverse M L)

theorem invD {L x : Γ → M.obj} (l : V A L) (u : V A x) :
    D A (fun z => BelowInverse M (L z) (x z)) := by
  apply D.ex
  let t := V.last A
  exact (t.mem (V.const _)).and ((t.mem l.up).neg.and
    ((numTimes (numTimes (numQReadNum u.up) (numQReadNum t)) (Num.const _)).lt
      (numTimes (Num.const _) (numTimes (numQReadDen u.up) (numQReadDen t)))))

theorem vReciprocal {L : Γ → M.obj} (l : V A L) :
    V A (fun z => reciprocal M (L z)) :=
  vPart (V.const _) (invD l.up.up (V.last _))

theorem reciprocal_spec (L x : M.obj) : M.mem x (reciprocal M L) ↔
    M.mem x (PositiveQ M) ∧ ∃ r, ¬ cutHas L r ∧ QLt (qRead M x) (qDiv (qOne M) r) := by
  apply Iff.trans (Chart.part_spec (invD (V.const L) (V.root M)) x)
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨t,b,h,u⟩
    exact ⟨qRead M t,by rwa [cutHas,qCode_read b],q_lt_div_iff.mpr u⟩
  rintro ⟨r,e,v⟩
  exact ⟨qCode r,qCode_mem _,e,by rw [qRead_code];exact q_lt_div_iff.mp v⟩

theorem reciprocal_mem (L : M.obj) : M.mem (reciprocal M L) (NumberCuts M) := by
  apply (numerical_cut_spec _).mpr
  refine ⟨fun _ e => ((reciprocal_spec _ _).mp e).1,?_,?_⟩
  · intro a b ha hb t
    obtain ⟨v,r,n,l⟩ := (reciprocal_spec _ _).mp hb
    exact (reciprocal_spec _ _).mpr ⟨ha,r,n,qLt_trans ((fractionOrder_cmp_read ha v).mp t) l⟩
  intro a e
  obtain ⟨v,r,n,l⟩ := (reciprocal_spec _ _).mp e
  obtain ⟨b,t,w⟩ := q_dense l
  exact ⟨qCode b,(reciprocal_spec _ _).mpr ⟨qCode_mem _,r,n,by rwa [qRead_code]⟩,
    (fractionOrder_cmp_read v (qCode_mem _)).mpr (by rwa [qRead_code])⟩

theorem q_mul_equiv (a : QPos M) {b c : QPos M} (e : QEq b c) :
    QEq (qMul a b) (qMul a c) := by
  unfold QEq qMul
  dsimp only
  rw [mul_assoc,mul_assoc,mul_left_comm b.num a.den,mul_left_comm c.num a.den,e]

theorem inner_fraction (l : M.mem L (NumberCuts M)) (b : M.sub L (CutOne M))
    (p : PositiveCut M L) {q : QPos M} (t : QLt q (qOne M)) :
    ∃ a u, cutHas L a ∧ ¬ cutHas L u ∧ QLt (qMul q u) a := by
  obtain ⟨x,k⟩ := p
  have h : cutHas L (qRead M x) := by rwa [cutHas,qCode_read (((numerical_cut_spec _).mp l).1 _ k)]
  let d := qSub (qOne M) q t
  let ε := qMul (qRead M x) d
  obtain ⟨u,n,w⟩ := upper_rational_near_cut l b ε
  have j : QLt (qAdd (qMul q u) ε) u := by
    apply (qEq_lt_left (q_add_comm _ _)).mpr
    apply (qEq_lt_right (q_mul_one u)).mp
    have y := q_mul_equiv u (q_sub_add (qOne M) q t)
    apply (qEq_lt_right y).mp
    apply (qEq_lt_right (q_mul_add _ _ _)).mpr
    apply (qEq_lt_right (q_add_congr_right _ (q_mul_comm q u))).mp
    exact (q_add_lt_right _).mpr ((q_mul_lt_right _).mpr (cut_no_larger l n h))
  rcases (cutAdd_has l (rationalCut_mem ε) u).mp w with y|y|⟨a,r,v,o,f⟩
  · exact (n y).elim
  · exact (qLt_irrefl u (qLt_trans ((rationalCut_has _ _).mp y)
      (qLt_trans (q_lt_add_right _ _) j))).elim
  exact ⟨a,u,v,n,(q_add_lt_right ε).mp (qLt_trans j (qLt_trans f
    ((q_add_lt_left _).mpr ((rationalCut_has _ _).mp o))))⟩

theorem reciprocal_identity (l : M.mem L (NumberCuts M)) (b : M.sub L (CutOne M))
    (p : PositiveCut M L) : CutMul M (reciprocal M L) L = CutOne M := by
  apply numerical_cut_ext (cutMul_mem (reciprocal_mem _) l) (cutOne_mem M)
  intro q
  rw [cutMul_has (reciprocal_mem _) l,CutOne,rationalCut_has]
  constructor
  · rintro ⟨a,x,h,e,t⟩
    obtain ⟨_,r,n,j⟩ := (reciprocal_spec _ _).mp h
    rw [qRead_code,q_lt_div_iff] at j
    exact qLt_trans t (qLt_trans ((q_mul_lt_left a).mpr (cut_no_larger l n e)) j)
  intro t
  obtain ⟨a,u,h,n,j⟩ := inner_fraction l b p t
  have r : QLt q (qMul (qDiv (qOne M) u) a) := by
    apply (qEq_lt_right (q_mul_comm _ _)).mpr
    apply (q_mul_lt_right u).mp
    apply (qEq_lt_right (q_mul_assoc _ _ _)).mpr
    apply (qEq_lt_right (q_mul_equiv a (q_mul_div_cancel _ _))).mpr
    exact (qEq_lt_right (q_mul_one a)).mpr j
  obtain ⟨v,w,k⟩ := q_mul_left_rounded r
  exact ⟨v,a,(reciprocal_spec _ _).mpr ⟨qCode_mem _,u,n,by rwa [qRead_code]⟩,h,k⟩

end IU8101.FO.Probability
