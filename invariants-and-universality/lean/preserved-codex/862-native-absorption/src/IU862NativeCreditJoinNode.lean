import IU862NativeCreditReplyFloor

/-! One simultaneous move of two second-player strategies. The same
child can be chosen with strictly positive combined reserve. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Arithmetic
open IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 7300000
set_option maxRecDepth 7500

variable {Γ : Type u} {C : Ctx M Γ}

def ReplyOffers (M : Model.{u}) (g : M.obj) (n : N M) (x : Real M)
    (q : N M) (f : Fn M) (b : N M) :=
  collect M (fun z => M.mem z (PositiveQ M) ∧ ∃ h : N M, LegalCredit M g n x q h ∧
    f h = b ∧ z = (PickCredit h b).v)

theorem replyOffers_spec (g : M.obj) (n : N M) (x : Real M) (q : N M)
    {f : Fn M} (hf : Inside f) (b : N M) (z : M.obj) :
    M.mem z (ReplyOffers M g n x q f b) ↔ M.mem z (PositiveQ M) ∧
      ∃ h : N M, LegalCredit M g n x q h ∧ f h = b ∧ z = (PickCredit h b).v := by
  apply collect_spec
  have d : D (base M) (fun z => ∃ h : N M, LegalCredit M g n x q h ∧
      f h = b ∧ z = (PickCredit h b).v) := by
    apply D.exN
    let i := Num.norm (V.last (base M))
    exact (dLegalCredit g (Num.const n) (Num.const q) i (RV.const x)).and
      ((((FnV.fixed hf).call i).eq (Num.const b)).and
        ((V.root M).up.eq (numPickCredit i (Num.const b)).v))
  exact sep (PositiveQ M) d

def ReplyLegal (M : Model.{u}) (g : M.obj) (n : N M) (x : Real M)
    (q : N M) (f : Fn M) :=
  ∀ h, LegalCredit M g n x q h → LegalChoice h (f h)

theorem replyOffers_selected (g : M.obj) (n : N M) (x : Real M) (q : N M)
    {f : Fn M} (hf : Inside f) (r : ReplyLegal M g n x q f)
    {h : N M} (hl : LegalCredit M g n x q h) :
    M.mem (PickCredit h (f h)).v (ReplyOffers M g n x q f (f h)) :=
  (replyOffers_spec g n x q hf _ _).mpr
    ⟨(legal_choice_preserves_capacity hl (r _ hl)).1,h,hl,rfl,rfl⟩

def SideFloor (M : Model.{u}) (g : M.obj) (n : N M) (x : Real M)
    (q : N M) (f : Fn M) (b : N M) :=
  OfferFloor M (TapeMassAt M g (S n) (ChildTape M x n b)) (ReplyOffers M g n x q f b)

theorem sideFloor_mem (g : M.obj) (n : N M) (x : Real M) (q : N M) (f : Fn M) (b : N M) :
    M.mem (SideFloor M g n x q f b) (NumberCuts M) := offerFloor_mem _ _

theorem eligible_encoded {g : M.obj} {n b : N M} {x : Real M} {q : QPos M}
    (h : cutHas (TapeMassAt M g (S n) (ChildTape M x n b)) q) :
    EligibleCredit M g n x b (EncodeCredit q) :=
  .inr ⟨by rw [encodeCredit_val]; exact qCode_mem q,by rwa [encodeCredit_val]⟩

theorem no_reply_at_floor {g : M.obj} {n b : N M} {x : Real M} {q h : N M} {a : QPos M}
    {f : Fn M} (hf : Inside f) (rl : ReplyLegal M g n x q f)
    (l : LegalCredit M g n x q h) (e : f h = b) (v : PickCredit h b = EncodeCredit a)
    (aF : cutHas (SideFloor M g n x q f b) a) : False := by
  have o := replyOffers_selected g n x q hf rl l
  rw [e,v,encodeCredit_val] at o
  have d := offerFloor_strict aF o
  rw [qRead_code] at d
  exact qLt_irrefl _ d

theorem both_floors_le_initial {g : M.obj} {n : N M} {x : Real M} {q : QPos M}
    {f : Fn M} (hf : Inside f) (rl : ReplyLegal M g n x (EncodeCredit q) f)
    (caps : ∀ b, M.mem (TapeMassAt M g (S n) (ChildTape M x n b)) (NumberCuts M)) :
    M.sub (CutAdd M (SideFloor M g n x (EncodeCredit q) f 0)
      (SideFloor M g n x (EncodeCredit q) f 1)) (RationalCut M q) := by
  let L := SideFloor M g n x (EncodeCredit q) f 0
  let R := SideFloor M g n x (EncodeCredit q) f 1
  have lc := sideFloor_mem g n x (EncodeCredit q) f 0
  have rc := sideFloor_mem g n x (EncodeCredit q) f 1
  intro z hh
  have zz := qCode_read (((numerical_cut_spec _).mp (cutAdd_mem lc rc)).1 _ hh)
  let p := qRead M z
  have h : cutHas (CutAdd M L R) p := by rwa [cutHas,zz]
  rw [← zz]
  apply (rationalCut_has _ _).mpr
  apply Classical.byContradiction
  intro u
  rcases (cutAdd_has lc rc p).mp h with pl|pr|⟨a,b,ha,hb,pab⟩
  · obtain ⟨a,ha,pa⟩ := numerical_cut_round lc pl
    let r := cp (EncodeCredit a) 0
    have t : LegalCredit M g n x (EncodeCredit q) r := by
      unfold LegalCredit r
      simp only [lo_cp,hi_cp,encodeCredit_val,announcedCredit_code,announcedCredit_zero]
      refine ⟨eligible_encoded (offerFloor_below_capacity (caps 0) _ ha),.inl rfl,?_⟩
      rw [cut_add_zero (rationalCut_mem a)]
      exact (rationalCut_has _ _).mpr (qLt_left_of_not_lt u pa)
    rcases rl r t with ⟨e,_⟩|⟨_,bad⟩
    · exact no_reply_at_floor hf rl t e (by simp only [PickCredit,ite_true,r,lo_cp]) ha
    · exact bad (hi_cp _ _)
  · obtain ⟨b,hb,pb⟩ := numerical_cut_round rc pr
    let r := cp 0 (EncodeCredit b)
    have t : LegalCredit M g n x (EncodeCredit q) r := by
      unfold LegalCredit r
      simp only [lo_cp,hi_cp,encodeCredit_val,announcedCredit_code,announcedCredit_zero]
      refine ⟨.inl rfl,eligible_encoded (offerFloor_below_capacity (caps 1) _ hb),?_⟩
      rw [cutAdd_comm (numerical_zero M) (rationalCut_mem b),cut_add_zero (rationalCut_mem b)]
      exact (rationalCut_has _ _).mpr (qLt_left_of_not_lt u pb)
    rcases rl r t with ⟨_,bad⟩|⟨e,_⟩
    · exact bad (lo_cp _ _)
    · exact no_reply_at_floor hf rl t e (by simp only [PickCredit,ite_eq_right (@nz M),r,hi_cp]) hb
  · let r := cp (EncodeCredit a) (EncodeCredit b)
    have t : LegalCredit M g n x (EncodeCredit q) r := by
      unfold LegalCredit r
      simp only [lo_cp,hi_cp,encodeCredit_val,announcedCredit_code]
      refine ⟨eligible_encoded (offerFloor_below_capacity (caps 0) _ ha),
        eligible_encoded (offerFloor_below_capacity (caps 1) _ hb),?_⟩
      rw [cut_add_rational]
      exact (rationalCut_has _ _).mpr (qLt_left_of_not_lt u pab)
    rcases rl r t with ⟨e,_⟩|⟨e,_⟩
    · exact no_reply_at_floor hf rl t e (by simp only [PickCredit,ite_true,r,lo_cp]) ha
    · exact no_reply_at_floor hf rl t e (by simp only [PickCredit,ite_eq_right (@nz M),r,hi_cp]) hb

theorem cut_add_rotate_four {A B C D : M.obj} (a : M.mem A (NumberCuts M))
    (b : M.mem B (NumberCuts M)) (c : M.mem C (NumberCuts M)) (d : M.mem D (NumberCuts M)) :
    CutAdd M (CutAdd M A B) (CutAdd M C D) = CutAdd M (CutAdd M A C) (CutAdd M B D) := by
  rw [← cut_add_assoc (cutAdd_mem a b) c d,cut_add_rotate a b c,
    cut_add_assoc (cutAdd_mem a c) b d]

theorem coupled_legal_split {g : M.obj} {n : N M} {x : Real M} {q r : QPos M}
    {f h : Fn M} (hf : Inside f) (hh : Inside h)
    (p : ProjectiveCylinders M (NumberCuts M) (CutOne M) (CutOperator M false) g)
    (bound : ∀ b, M.sub (TapeMassAt M g (S n) (ChildTape M x n b)) (CutOne M))
    (left : ReplyLegal M g n x (EncodeCredit q) f)
    (right : ReplyLegal M g n x (EncodeCredit r) h)
    (surplus : cutHas (TapeMassAt M g n x) (qAdd q r)) :
    ∃ a d, LegalCredit M g n x (EncodeCredit q) a ∧ LegalCredit M g n x (EncodeCredit r) d ∧
      f a = h d ∧ cutHas (TapeMassAt M g (S n) (ChildTape M x n (f a)))
        (qAdd (qRead M (PickCredit a (f a)).v) (qRead M (PickCredit d (h d)).v)) := by
  let K := fun b => TapeMassAt M g (S n) (ChildTape M x n b)
  let F := SideFloor M g n x (EncodeCredit q) f
  let H := SideFloor M g n x (EncodeCredit r) h
  have cm (b : N M) : M.mem (K b) (NumberCuts M) :=
    p.1.2 _ (pair_mem (S n).ok ((C_spec _).mpr ⟨_,rfl⟩))
  have cf (b : N M) : M.mem (F b) (NumberCuts M) := sideFloor_mem _ _ _ _ _ _
  have ch (b : N M) : M.mem (H b) (NumberCuts M) := sideFloor_mem _ _ _ _ _ _
  apply Classical.byContradiction
  intro no
  have cover (b : N M) : M.sub (K b) (CutAdd M (F b) (H b)) := by
    apply coupled_floor_cover (cm b) (bound b)
    intro a d A D e
    obtain ⟨_,u,up,ub,rfl⟩ := (replyOffers_spec g n x (EncodeCredit q) hf b a).mp A
    obtain ⟨_,v,vp,vb,rfl⟩ := (replyOffers_spec g n x (EncodeCredit r) hh b d).mp D
    apply no
    exact ⟨u,v,up,vp,ub.trans vb.symm,by rwa [ub,vb]⟩
  have lp := both_floors_le_initial hf left cm
  have rp := both_floors_le_initial hh right cm
  have s := cut_add_mono (cm 0) (cm 1) (cutAdd_mem (cf 0) (ch 0))
    (cutAdd_mem (cf 1) (ch 1)) (cover 0) (cover 1)
  rw [cut_add_rotate_four (cf 0) (ch 0) (cf 1) (ch 1)] at s
  have sf := cut_add_mono (cutAdd_mem (cf 0) (cf 1)) (cutAdd_mem (ch 0) (ch 1))
    (rationalCut_mem q) (rationalCut_mem r) lp rp
  have e := p.2.2.2 n x
  change TapeMassAt M g n x = Apply2 M (CutOperator M false) (K 0) (K 1) at e
  rw [cutOperator_read false (cm 0) (cm 1)] at e
  rw [e] at surplus
  have bad := sf _ (s _ surplus)
  rw [cut_add_rational] at bad
  exact qLt_irrefl _ ((rationalCut_has _ _).mp bad)

end IU862.Native.Arithmetic
end
