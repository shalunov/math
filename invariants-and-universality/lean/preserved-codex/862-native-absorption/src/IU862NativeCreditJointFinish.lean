import IU862NativeCreditJointReadback

/-! The two legal counterplays have a single literal real outcome.
This gives genuine inner closed approximation for arbitrary events of
the model and the actual arbitrary coded product law. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Arithmetic
open IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 7100000
set_option maxRecDepth 7500

theorem encodeCredit_read_eq {i : N M} (h : M.mem i.v (PositiveQ M)) :
    EncodeCredit (qRead M i.v) = i := by
  apply N.ext
  rw [encodeCredit_val,qCode_read h]

theorem JointGame.replyLegal (J : JointGame M) (E : Bool → M.obj)
    (cap : ProjectiveCylinders M (NumberCuts M) (CutOne M) (CutOperator M false) J.cylinder)
    (wins : ∀ side, CreditStrategyII M J.cylinder (E side) (J.init side) (J.strategy side))
    {n : N M} (h : ∀ j, j < n → J.good j) (side : Bool) :
    ReplyLegal M J.cylinder n (J.tapeAt n) (J.credit side n) (IU821FO.moveII (J.strategy side) n (J.hist side n)) := by
  have t := replyLegal_from_winning cap (J.strategy_in side) (J.offer_in side) (J.answer_in side)
    (J.follows side) (wins side) (J.legal_play_prefix cap h side)
  rw [J.hist_exact,J.credit_exact] at t
  exact fun w d => t w ((legal_credit_tape_prefix cap (J.word_common_prefix h side)).mp d)

theorem JointGame.positive_credit (J : JointGame M)
    (root : ∀ side, M.mem (J.init side).v (PositiveQ M))
    {n : N M} (h : ∀ j, j < n → J.good j) (side : Bool) :
    M.mem (J.credit side n).v (PositiveQ M) := by
  rcases casesN n with rfl | ⟨j,rfl⟩
  · rw [J.credit0]; exact root side
  · rw [J.creditS]
    have u := J.good_fields j (h j (next j))
    cases side
    · exact (legal_choice_preserves_capacity u.2.1 u.2.2.2.1).1
    · exact (legal_choice_preserves_capacity u.1 u.2.2.1).1

theorem JointGame.surplus (J : JointGame M)
    (cap : ProjectiveCylinders M (NumberCuts M) (CutOne M) (CutOperator M false) J.cylinder)
    (root : cutHas (CutOne M) (qAdd (qRead M J.first.v) (qRead M J.second.v)))
    {n : N M} (h : ∀ j, j < n → J.good j) :
    PairCreditSurplus M J.cylinder n (J.tapeAt n) (J.credit true n) (J.credit false n) := by
  rcases casesN n with rfl | ⟨j,rfl⟩
  · unfold PairCreditSurplus TapeMassAt
    rw [J.credit0,J.credit0,cap.2.1]
    exact root
  · have u := (J.good_fields j (h j (next j))).2.2.2.2.2
    unfold PairCreditSurplus TapeMassAt at u ⊢
    rw [J.creditS,J.creditS,cap.2.2.1 _ _ _ (J.tapeAt_succ j)]
    exact u

theorem JointGame.extend (J : JointGame M) (E : Bool → M.obj)
    (cap : ProjectiveCylinders M (NumberCuts M) (CutOne M) (CutOperator M false) J.cylinder)
    (bound : ∀ n x, M.sub (TapeMassAt M J.cylinder n x) (CutOne M))
    (wins : ∀ side, CreditStrategyII M J.cylinder (E side) (J.init side) (J.strategy side))
    (pos : ∀ side, M.mem (J.init side).v (PositiveQ M))
    (room : cutHas (CutOne M) (qAdd (qRead M J.first.v) (qRead M J.second.v)))
    {n : N M} (h : ∀ j, j < n → J.good j) : J.good n := by
  apply pairMin_spec J.cylinder J.left_in J.right_in n (J.st n)
  have h0 := J.replyLegal E cap wins h true
  have h1 := J.replyLegal E cap wins h false
  have e0 := encodeCredit_read_eq (J.positive_credit pos h true)
  have e1 := encodeCredit_read_eq (J.positive_credit pos h false)
  have c := J.surplus cap room h
  obtain ⟨a,b,l,r,e,z⟩ := coupled_legal_split
    (creditResponse_in J.left_in n (J.hist true n))
    (creditResponse_in J.right_in n (J.hist false n)) cap (fun d => bound _ _)
    (by rwa [e0]) (by rwa [e1]) c
  rw [e0] at l
  rw [e1] at r
  exact ⟨cp a b,by
    unfold PairFits
    simp only [lo_cp,hi_cp]
    exact ⟨l,r,h0 _ l,h1 _ r,e,z⟩⟩

theorem JointGame.all_good (J : JointGame M) (E : Bool → M.obj)
    (cap : ProjectiveCylinders M (NumberCuts M) (CutOne M) (CutOperator M false) J.cylinder)
    (bound : ∀ n x, M.sub (TapeMassAt M J.cylinder n x) (CutOne M))
    (wins : ∀ side, CreditStrategyII M J.cylinder (E side) (J.init side) (J.strategy side))
    (pos : ∀ side, M.mem (J.init side).v (PositiveQ M))
    (room : cutHas (CutOne M) (qAdd (qRead M J.first.v) (qRead M J.second.v))) :
    ∀ n, J.good n := by
  intro n
  have pre (k : N M) : ∀ j, j < k → J.good j := by
    apply D.ind (r:=fun i => ∀ j, j < i → J.good j) _ _ _ k
    · apply D.allN
      let i := Num.norm (V.last (base M))
      exact (i.lt (Num.norm (V.root M)).up).imp (J.dGood i)
    · exact fun j h => (lt0 j h).elim
    · intro k ih j e
      rcases ltS.mp e with rfl|z
      · exact J.extend E cap bound wins pos room ih
      · exact ih j z
  exact pre (S n) n (next n)

theorem JointGame.no_two_ii (J : JointGame M) (E : M.obj)
    (cap : ProjectiveCylinders M (NumberCuts M) (CutOne M) (CutOperator M false) J.cylinder)
    (bound : ∀ n x, M.sub (TapeMassAt M J.cylinder n x) (CutOne M))
    (l : CreditStrategyII M J.cylinder E J.first J.left)
    (r : CreditStrategyII M J.cylinder (ClopenDiff M (IU882.C M) E) J.second J.right)
    (pos : ∀ side, M.mem (J.init side).v (PositiveQ M))
    (room : cutHas (CutOne M) (qAdd (qRead M J.first.v) (qRead M J.second.v))) : False := by
  let W : Bool → M.obj := fun side => if side then E else ClopenDiff M (IU882.C M) E
  have U (side : Bool) : CreditStrategyII M J.cylinder (W side) (J.init side) (J.strategy side) := by
    cases side; exact r; exact l
  have a := J.all_good W cap bound U pos room
  have legal (side : Bool) (n : N M) :=
    J.legal_play_prefix cap (n:=S n) (fun i _ => a i) side n (next n)
  have eq : J.answer true = J.answer false :=
    funext fun n => (J.good_fields n (a n)).2.2.2.2.1
  let x := tape (J.answer true)
  by_cases e : M.mem x.v E
  · exact l _ _ (J.offer_in true) (J.answer_in true) (J.follows true) (.inr ⟨legal true,e⟩)
  · have B : M.mem (tape (J.answer false)).v (ClopenDiff M (IU882.C M) E) := by
      rw [← eq]
      exact (clopenDiff_spec _ _ _).mpr ⟨(C_spec _).mpr ⟨x,rfl⟩,e⟩
    exact r _ _ (J.offer_in false) (J.answer_in false) (J.follows false) (.inr ⟨legal false,B⟩)

theorem product_tapeMass_bounded {Borel laws : M.obj} (μ : CodedRowProbabilities M Borel laws)
    (n : N M) (x : Real M) :
    M.sub (TapeMassAt M (ProductWeight M laws) n x) (CutOne M) := by
  have p := numeric_product_weights μ
  have content := numeric_product_content μ
  have cyl := tapeCylinder_clopen n x
  have e := clopen_mass_cylinder (numerical_additive M) p n x
  have back := at_read (clopenLaw_graph (NumberCuts M) M.empty (CutOperator M false) (ProductWeight M laws))
    ((clopenSpace_spec _).mpr cyl)
  change read M (ProductClopen M laws) (TapeCylinder M n x) =
    ClopenMass M (NumberCuts M) M.empty (CutOperator M false) (ProductWeight M laws) (TapeCylinder M n x) at back
  have b := numeric_content_mono content cyl (clopen_full M) cyl.1
  rw [content.2.2.1] at b
  rwa [back,e] at b

theorem compact_inner_from_internal_AD {Borel laws E : M.obj} {q : QPos M}
    (μ : CodedRowProbabilities M Borel laws) (ad : AD M) (cancel : BoundedCutCancel M)
    (Esub : M.sub E (IU882.C M)) (inE : cutHas (OuterCandidate M (ProductClopen M laws) E) q) :
    ∃ K, M.mem K (ActualBorel M) ∧ ModelOpen M (ClopenDiff M (IU882.C M) K) ∧
      M.sub K E ∧ M.sub (RationalCut M q) (read M (ActualMeasure M (ProductClopen M laws)) K) := by
  let g := ProductWeight M laws
  let v := ProductClopen M laws
  let A := OuterCandidate M v E
  have content := numeric_product_content μ
  have q1 := (rationalCut_has _ _).mp (outer_candidate_bounded content Esub _ inE)
  rcases credit_game_determined ad g E (EncodeCredit q) with ⟨s,hs,w⟩ | ⟨s,hs,w⟩
  · exact first_player_closed_lower μ ad cancel q1 hs w
  · obtain ⟨z,ze,qz⟩ := numerical_cut_round (outer_candidate_mem v E) inE
    have z1 := (rationalCut_has _ _).mp (outer_candidate_bounded content Esub _ ze)
    obtain ⟨b,qb,bz⟩ := q_dense qz
    have b1 := qLt_trans bz z1
    let r := qSub (qOne M) b b1
    have eq : QEq (qAdd r b) (qOne M) := q_sub_add _ _ b1
    have eq' := qEq_trans (q_add_comm b r) eq
    have qr : QLt (qAdd q r) (qOne M) := (qEq_lt_right eq').mp ((q_add_lt_right r).mpr qb)
    have r1 := qLt_trans (q_lt_add_right q r) qr
    have zr : QLt (qOne M) (qAdd z r) := (qEq_lt_left eq').mp ((q_add_lt_right r).mpr bz)
    let Ec := ClopenDiff M (IU882.C M) E
    rcases credit_game_determined ad g Ec (EncodeCredit r) with ⟨t,ht,u⟩ | ⟨t,ht,u⟩
    · obtain ⟨K,Kb,Ko,sub,m⟩ := first_player_closed_lower μ ad cancel r1 ht u
      let U := ClopenDiff M (IU882.C M) K
      have cover : M.sub E U := fun x h => (clopenDiff_spec _ _ _).mpr ⟨Esub x h,
        fun k => ((clopenDiff_spec _ _ _).mp (sub x k)).2 h⟩
      have Ub := actualBorel_open Ko
      have oz := outer_candidate_mono cover _ ze
      rw [← actualMeasure_read v Ub] at oz
      obtain out | ⟨rr,rrlt,one⟩ := q_add_right_rounded zr
      · exact (qLt_irrefl _ (qLt_trans out z1)).elim
      have rrK := m _ ((rationalCut_has _ _).mpr rrlt)
      have az := (actualMeasure_maps v).2 _ Ub
      have ar := (actualMeasure_maps v).2 _ Kb
      have a := (cutAdd_has az ar (qOne M)).mpr (.inr (.inr ⟨z,rr,oz,rrK,one⟩))
      rw [cutAdd_comm az ar,complement_measure_sum ad content Kb] at a
      exact (qLt_irrefl _ ((rationalCut_has _ _).mp a)).elim
    · let J : JointGame M := ⟨g,s,t,EncodeCredit q,EncodeCredit r,hs,ht⟩
      have pos (side : Bool) : M.mem (J.init side).v (PositiveQ M) := by
        cases side
        · exact (encodeCredit_val r).symm ▸ qCode_mem r
        · exact (encodeCredit_val q).symm ▸ qCode_mem q
      have room : cutHas (CutOne M) (qAdd (qRead M J.first.v) (qRead M J.second.v)) := by
        change cutHas (CutOne M) (qAdd (qRead M (EncodeCredit q).v) (qRead M (EncodeCredit r).v))
        rw [encodeCredit_val,encodeCredit_val,qRead_code,qRead_code]
        exact (rationalCut_has _ _).mpr qr
      exact (J.no_two_ii E (numeric_product_weights μ) (product_tapeMass_bounded μ) w u pos room).elim

end IU862.Native.Arithmetic
end
