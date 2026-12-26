import IU862NativeRationalCarrier

/-! Addition and multiplication of actual sets of physical fractions.
The zero cut is the empty set, and all cuts include their rounded
lower part only. No existence of a product measure is used. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Arithmetic
open IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 4800000
set_option maxRecDepth 5900

def qOp (prod : Bool) (a b : QPos M) := if prod then qMul a b else qAdd a b

def Spread (M : Model.{u}) (prod : Bool) (A B x : M.obj) :=
  ∃ a, M.mem a A ∧ ∃ b, M.mem b B ∧ QLt (qRead M x) (qOp prod (qRead M a) (qRead M b))

variable {Γ : Type u} {A : Ctx M Γ}

theorem dQOpLt (prod : Bool) {x a b : Γ → M.obj} (dx : V A x) (da : V A a) (db : V A b) :
    D A (fun t => QLt (qRead M (x t)) (qOp prod (qRead M (a t)) (qRead M (b t)))) := by
  cases prod
  · exact (numTimes (numQReadNum dx) (numTimes (numQReadDen da) (numQReadDen db))).lt
      (numTimes ((numTimes (numQReadNum da) (numQReadDen db)).add
        (numTimes (numQReadNum db) (numQReadDen da))) (numQReadDen dx))
  · exact (numTimes (numQReadNum dx) (numTimes (numQReadDen da) (numQReadDen db))).lt
      (numTimes (numTimes (numQReadNum da) (numQReadNum db)) (numQReadDen dx))

theorem dSpread (prod : Bool) {L R x : Γ → M.obj} (dL : V A L) (dR : V A R) (dx : V A x) :
    D A (fun t => Spread M prod (L t) (R t) (x t)) := by
  apply D.ex
  apply D.and ((V.last A).mem dL.up)
  apply D.ex
  let a := (V.last A).up
  let b := V.last A.up
  exact (b.mem dR.up.up).and (dQOpLt prod dx.up.up a b)

def CutOpTest (M : Model.{u}) (prod : Bool) (A B x : M.obj) :=
  if prod then Spread M prod A B x else M.mem x A ∨ M.mem x B ∨ Spread M prod A B x

def CutOp (M : Model.{u}) (prod : Bool) (A B : M.obj) :=
  collect M fun x => M.mem x (PositiveQ M) ∧ CutOpTest M prod A B x

abbrev CutAdd (M : Model.{u}) := CutOp M false
abbrev CutMul (M : Model.{u}) := CutOp M true

theorem dCutOpTest (prod : Bool) {L R x : Γ → M.obj} (dL : V A L) (dR : V A R) (dx : V A x) :
    D A (fun t => CutOpTest M prod (L t) (R t) (x t)) := by
  cases prod
  · exact (dx.mem dL).or ((dx.mem dR).or (dSpread false dL dR dx))
  · exact dSpread true dL dR dx

theorem cutOp_spec (prod : Bool) (A B x : M.obj) :
    M.mem x (CutOp M prod A B) ↔ M.mem x (PositiveQ M) ∧ CutOpTest M prod A B x :=
  collect_spec _ (sep _ (dCutOpTest prod (V.const A) (V.const B) (V.root M))) _

theorem vCutOp (prod : Bool) {L R : Γ → M.obj} (dL : V A L) (dR : V A R) :
    V A (fun t => CutOp M prod (L t) (R t)) := by
  apply V.spec (r:=fun t A => ∀ x, M.mem x A ↔ M.mem x (PositiveQ M) ∧ CutOpTest M prod (L t) (R t) x)
  · apply D.all
    let x := V.last A.up
    exact (x.mem (V.last A).up).iff ((x.mem (V.const _)).and (dCutOpTest prod dL.up.up dR.up.up x))
  · exact fun t A => ⟨fun h => M.ext _ _ fun x => (h x).trans (cutOp_spec _ _ _ x).symm,
      by rintro rfl; exact cutOp_spec _ _ _⟩

theorem cutOp_has {L R : M.obj} (prod : Bool) (l : M.mem L (NumberCuts M))
    (r : M.mem R (NumberCuts M)) (x : QPos M) :
    cutHas (CutOp M prod L R) x ↔
      (if prod then (∃ a b : QPos M, cutHas L a ∧ cutHas R b ∧ QLt x (qMul a b))
        else cutHas L x ∨ cutHas R x ∨ (∃ a b : QPos M, cutHas L a ∧ cutHas R b ∧ QLt x (qAdd a b))) := by
  unfold cutHas
  rw [cutOp_spec,and_iff_right (qCode_mem x)]
  have e : Spread M prod L R (qCode x) ↔
      ∃ a b : QPos M, cutHas L a ∧ cutHas R b ∧ QLt x (qOp prod a b) := by
    constructor
    · rintro ⟨a,la,b,rb,t⟩
      have ha := qCode_read (((numerical_cut_spec L).mp l).1 a la)
      have hb := qCode_read (((numerical_cut_spec R).mp r).1 b rb)
      refine ⟨qRead M a,qRead M b,by rwa [cutHas,ha],by rwa [cutHas,hb],?_⟩
      rwa [qRead_code] at t
    · rintro ⟨a,b,la,rb,t⟩
      exact ⟨qCode a,la,qCode b,rb,by simpa only [qRead_code] using t⟩
  change CutOpTest M prod L R (qCode x) ↔ _
  cases prod
  · exact or_congr Iff.rfl (or_congr Iff.rfl e)
  · exact e

theorem cutAdd_has {L R : M.obj} (l : M.mem L (NumberCuts M)) (r : M.mem R (NumberCuts M)) (x : QPos M) :
    cutHas (CutAdd M L R) x ↔
      cutHas L x ∨ cutHas R x ∨ ∃ a b : QPos M, cutHas L a ∧ cutHas R b ∧ QLt x (qAdd a b) :=
  cutOp_has false l r x

theorem cutMul_has {L R : M.obj} (l : M.mem L (NumberCuts M)) (r : M.mem R (NumberCuts M)) (x : QPos M) :
    cutHas (CutMul M L R) x ↔ ∃ a b : QPos M, cutHas L a ∧ cutHas R b ∧ QLt x (qMul a b) :=
  cutOp_has true l r x

theorem cutOp_mem {L R : M.obj} (prod : Bool) (l : M.mem L (NumberCuts M)) (r : M.mem R (NumberCuts M)) :
    M.mem (CutOp M prod L R) (NumberCuts M) := by
  have qq : M.sub (CutOp M prod L R) (PositiveQ M) := fun _ h => ((cutOp_spec _ _ _ _).mp h).1
  have step {a b : QPos M} (cb : cutHas (CutOp M prod L R) b) (ab : QLt a b) :
      cutHas (CutOp M prod L R) a := by
    cases prod
    · rcases (cutAdd_has l r b).mp cb with L|R|⟨x,y,hx,hy,t⟩
      · exact (cutAdd_has l r a).mpr (.inl (numerical_cut_down l L ab))
      · exact (cutAdd_has l r a).mpr (.inr (.inl (numerical_cut_down r R ab)))
      · exact (cutAdd_has l r a).mpr (.inr (.inr ⟨x,y,hx,hy,qLt_trans ab t⟩))
    · obtain ⟨x,y,hx,hy,t⟩ := (cutMul_has l r b).mp cb
      exact (cutMul_has l r a).mpr ⟨x,y,hx,hy,qLt_trans ab t⟩
  have round {a : QPos M} (ha : cutHas (CutOp M prod L R) a) :
      ∃ q : QPos M, cutHas (CutOp M prod L R) q ∧ QLt a q := by
    cases prod
    · rcases (cutAdd_has l r a).mp ha with L|R|⟨x,y,hx,hy,t⟩
      · obtain ⟨q,c,e⟩ := numerical_cut_round l L
        exact ⟨q,(cutAdd_has l r q).mpr (.inl c),e⟩
      · obtain ⟨q,c,e⟩ := numerical_cut_round r R
        exact ⟨q,(cutAdd_has l r q).mpr (.inr (.inl c)),e⟩
      · obtain ⟨q,c,e⟩ := q_dense t
        exact ⟨q,(cutAdd_has l r q).mpr (.inr (.inr ⟨x,y,hx,hy,e⟩)),c⟩
    · obtain ⟨x,y,hx,hy,t⟩ := (cutMul_has l r a).mp ha
      obtain ⟨q,c,e⟩ := q_dense t
      exact ⟨q,(cutMul_has l r q).mpr ⟨x,y,hx,hy,e⟩,c⟩
  apply (numerical_cut_spec _).mpr
  refine ⟨qq,?_,?_⟩
  · intro a b ma mb ab
    have h := step (b:=qRead M b) (a:=qRead M a) (by rwa [cutHas,qCode_read (qq b mb)])
      ((fractionOrder_cmp_read ma (qq b mb)).mp ab)
    rwa [cutHas,qCode_read ma] at h
  · intro a ma
    obtain ⟨b,h,k⟩ := round (a:=qRead M a) (by rwa [cutHas,qCode_read (qq a ma)])
    exact ⟨qCode b,h,(fractionOrder_cmp_read (qq a ma) (qCode_mem b)).mpr (by rwa [qRead_code])⟩

theorem cutAdd_mem {L R : M.obj} (l : M.mem L (NumberCuts M)) (r : M.mem R (NumberCuts M)) :
    M.mem (CutAdd M L R) (NumberCuts M) := cutOp_mem false l r

theorem cutMul_mem {L R : M.obj} (l : M.mem L (NumberCuts M)) (r : M.mem R (NumberCuts M)) :
    M.mem (CutMul M L R) (NumberCuts M) := cutOp_mem true l r

theorem cut_add_zero {L : M.obj} (l : M.mem L (NumberCuts M)) : CutAdd M L M.empty = L := by
  have e := numerical_zero M
  apply numerical_cut_ext (cutAdd_mem l e) l
  intro q
  rw [cutAdd_has l e]
  exact ⟨fun h => by
    rcases h with a|a|⟨_,b,_,h,_⟩
    · exact a
    · exact (M.empty_spec _ a).elim
    · exact (M.empty_spec (qCode b) h).elim,
    fun h => .inl h⟩

theorem cut_op_comm {L R : M.obj} (prod : Bool) (l : M.mem L (NumberCuts M))
    (r : M.mem R (NumberCuts M)) : CutOp M prod L R = CutOp M prod R L := by
  apply numerical_cut_ext (cutOp_mem prod l r) (cutOp_mem prod r l)
  intro q
  cases prod
  · rw [cutOp_has false l r,cutOp_has false r l]
    constructor
    · rintro (h|h|⟨a,b,ha,hb,p⟩)
      · exact .inr (.inl h)
      · exact .inl h
      · exact .inr (.inr ⟨b,a,hb,ha,(qEq_lt_right (q_add_comm a b)).mp p⟩)
    · rintro (h|h|⟨a,b,ha,hb,p⟩)
      · exact .inr (.inl h)
      · exact .inl h
      · exact .inr (.inr ⟨b,a,hb,ha,(qEq_lt_right (q_add_comm a b)).mp p⟩)
  · rw [cutOp_has true l r,cutOp_has true r l]
    exact ⟨fun ⟨a,b,ha,hb,h⟩ => ⟨b,a,hb,ha,(qEq_lt_right (q_mul_comm a b)).mp h⟩,
      fun ⟨a,b,ha,hb,h⟩ => ⟨b,a,hb,ha,(qEq_lt_right (q_mul_comm a b)).mp h⟩⟩

theorem cut_mul_zero {L : M.obj} (l : M.mem L (NumberCuts M)) : CutMul M L M.empty = M.empty := by
  have e := numerical_zero M
  apply numerical_cut_ext (cutMul_mem l e) e
  intro q
  rw [cutMul_has l e]
  exact ⟨fun ⟨_,z,_,g,_⟩ => (M.empty_spec (qCode z) g).elim,fun a => (M.empty_spec _ a).elim⟩

theorem cut_mul_one {L : M.obj} (l : M.mem L (NumberCuts M)) : CutMul M L (CutOne M) = L := by
  apply numerical_cut_ext (cutMul_mem l (cutOne_mem M)) l
  intro q
  rw [cutMul_has l (cutOne_mem M)]
  constructor
  · rintro ⟨a,b,ha,hb,f⟩
    have y := (q_mul_lt_left a).mpr ((rationalCut_has _ _).mp hb)
    exact numerical_cut_down l ha ((qEq_lt_right (q_mul_one a)).mp (qLt_trans f y))
  · intro qL
    obtain ⟨a,ha,qa⟩ := numerical_cut_round l qL
    have g : QLt (qDiv q a) (qOne M) := (q_div_lt_iff).mpr
      ((qEq_lt_right (qEq_trans (q_mul_comm _ _) (q_mul_one a))).mpr qa)
    obtain ⟨b,ab,bo⟩ := q_dense g
    refine ⟨a,b,ha,(rationalCut_has _ _).mpr bo,?_⟩
    exact (qEq_lt_right (q_mul_comm _ _)).mp ((q_div_lt_iff).mp ab)

theorem cut_add_increasing {L R : M.obj} (l : M.mem L (NumberCuts M)) (r : M.mem R (NumberCuts M)) :
    M.sub L (CutAdd M L R) := by
  intro q h
  have d := qCode_read (((numerical_cut_spec L).mp l).1 q h)
  have o : cutHas L (qRead M q) := by rwa [cutHas,d]
  have t := (cutAdd_has l r (qRead M q)).mpr (.inl o)
  rwa [cutHas,d] at t

theorem cut_add_mono {L R L' R' : M.obj}
    (l : M.mem L (NumberCuts M)) (r : M.mem R (NumberCuts M))
    (l' : M.mem L' (NumberCuts M)) (r' : M.mem R' (NumberCuts M))
    (hl : M.sub L L') (hr : M.sub R R') : M.sub (CutAdd M L R) (CutAdd M L' R') := by
  intro q h
  have d := qCode_read (((numerical_cut_spec _).mp (cutAdd_mem l r)).1 q h)
  have o : cutHas (CutAdd M L R) (qRead M q) := by rwa [cutHas,d]
  have t : cutHas (CutAdd M L' R') (qRead M q) := by
    apply (cutAdd_has l' r' _).mpr
    rcases (cutAdd_has l r _).mp o with a|b|⟨x,y,hx,hy,e⟩
    · exact .inl (hl _ a)
    · exact .inr (.inl (hr _ b))
    · exact .inr (.inr ⟨x,y,hl _ hx,hr _ hy,e⟩)
  rwa [cutHas,d] at t

end IU862.Native.Arithmetic
end
