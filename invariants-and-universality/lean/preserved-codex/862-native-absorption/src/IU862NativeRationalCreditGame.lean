import IU862NativeDegreeDetermination

/-! Absolute rational-credit formulation of the determinacy game for
arbitrary model cylinder weights (the fair-coin case is Martin's
elementary measurability game). Every legal positive credit is checked
against the actual model cut of its own cylinder. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Arithmetic
open IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6200000
set_option maxRecDepth 7000

def TapeMassAt (M : Model.{u}) (g : M.obj) (n : N M) (x : Real M) :=
  read M g (M.ordered n.v x.v)

def AnnouncedCredit (M : Model.{u}) (i : N M) :=
  if i = 0 then M.empty else RationalCut M (qRead M i.v)

variable {Γ : Type u} {C : Ctx M Γ}

theorem vAnnouncedCredit {i : Γ → N M} (di : Num C i) :
    V C (fun t => AnnouncedCredit M (i t)) :=
  V.ite (di.eq (Num.const 0)) (V.const _) (vRationalCutRead di.v)

theorem announcedCredit_mem (i : N M) : M.mem (AnnouncedCredit M i) (NumberCuts M) := by
  unfold AnnouncedCredit
  split
  · exact numerical_zero M
  · exact rationalCut_mem _

def EncodeCredit (q : QPos M) := cp q.num q.den

theorem encodeCredit_ne_zero (q : QPos M) : EncodeCredit q ≠ 0 := by
  intro e
  have h : 0 < EncodeCredit q := tll q.num_pos (cpL q.num q.den)
  exact lt0 _ (e ▸ h)


theorem encodeCredit_val (q : QPos M) : (EncodeCredit q).v = qCode q := rfl

theorem announcedCredit_code (q : QPos M) : AnnouncedCredit M (EncodeCredit q) = RationalCut M q := by
  rw [AnnouncedCredit,ite_eq_right (encodeCredit_ne_zero q),encodeCredit_val,qRead_code]

theorem announcedCredit_zero (M : Model.{u}) : AnnouncedCredit M 0 = M.empty :=
  ite_eq_left rfl

def EligibleCredit (M : Model.{u}) (g : M.obj) (n : N M) (x : Real M) (b i : N M) :=
  i = 0 ∨ (M.mem i.v (PositiveQ M) ∧ M.mem i.v (TapeMassAt M g (S n) (ChildTape M x n b)))

def LegalCredit (M : Model.{u}) (g : M.obj) (n : N M) (x : Real M) (q h : N M) :=
  EligibleCredit M g n x 0 (lo h) ∧ EligibleCredit M g n x 1 (hi h) ∧
    M.mem q.v (CutAdd M (AnnouncedCredit M (lo h)) (AnnouncedCredit M (hi h)))

def LegalChoice (h b : N M) :=
  (b = 0 ∧ lo h ≠ 0) ∨ (b = 1 ∧ hi h ≠ 0)

def PickCredit (h b : N M) := if b = 0 then lo h else hi h

theorem numPickCredit {h b : Γ → N M} (dh : Num C h) (db : Num C b) :
    Num C (fun t => PickCredit (h t) (b t)) :=
  Num.cond (db.eq (Num.const 0)) dh.lo dh.hi

theorem vTapeMassAt (g : M.obj) {n : Γ → N M} {x : Γ → Real M}
    (dn : Num C n) (dx : RV C x) :
    V C (fun t => TapeMassAt M g (n t) (x t)) := (V.const g).rd (dn.v.ord dx.v)

theorem dEligibleCredit (g : M.obj) {n b i : Γ → N M} {x : Γ → Real M}
    (dn : Num C n) (db : Num C b) (di : Num C i) (dx : RV C x) :
    D C (fun t => EligibleCredit M g (n t) (x t) (b t) (i t)) :=
  (di.eq (Num.const 0)).or ((di.v.mem (V.const _)).and
    (di.v.mem (vTapeMassAt g dn.s (rvChildTape dx dn db))))

theorem dLegalCredit (g : M.obj) {n i h : Γ → N M} {x : Γ → Real M}
    (dn : Num C n) (di : Num C i) (dh : Num C h) (dx : RV C x) :
    D C (fun t => LegalCredit M g (n t) (x t) (i t) (h t)) :=
  (dEligibleCredit g dn (Num.const 0) dh.lo dx).and ((dEligibleCredit g dn (Num.const 1) dh.hi dx).and
    (di.v.mem (vCutOp false (vAnnouncedCredit dh.lo) (vAnnouncedCredit dh.hi))))

theorem dLegalChoice {h b : Γ → N M} (dh : Num C h) (db : Num C b) :
    D C (fun t => LegalChoice (h t) (b t)) :=
  ((db.eq (Num.const 0)).and (dh.lo.eq (Num.const 0)).neg).or
    ((db.eq (Num.const 1)).and (dh.hi.eq (Num.const 0)).neg)

theorem legal_credit_exists {g : M.obj} (p : ProjectiveCylinders M (NumberCuts M) (CutOne M)
    (CutOperator M false) g) (n : N M) (x : Real M) (q : QPos M)
    (h : M.mem (qCode q) (TapeMassAt M g n x)) :
    ∃ s : N M, LegalCredit M g n x (EncodeCredit q) s := by
  let L := TapeMassAt M g (S n) (ChildTape M x n 0)
  let R := TapeMassAt M g (S n) (ChildTape M x n 1)
  have l : M.mem L (NumberCuts M) := p.1.2 _ (pair_mem (S n).ok ((C_spec _).mpr ⟨_,rfl⟩))
  have r : M.mem R (NumberCuts M) := p.1.2 _ (pair_mem (S n).ok ((C_spec _).mpr ⟨_,rfl⟩))
  have e := p.2.2.2 n x
  change TapeMassAt M g n x = Apply2 M (CutOperator M false) L R at e
  rw [cutOperator_read false l r] at e
  rw [e] at h
  rcases (cutAdd_has l r q).mp h with xL|xR|⟨a,b,ha,hb,lt⟩
  · obtain ⟨a,ha,ra⟩ := numerical_cut_round l xL
    refine ⟨cp (EncodeCredit a) 0,?_⟩
    unfold LegalCredit
    simp only [lo_cp,hi_cp,encodeCredit_val,announcedCredit_code,announcedCredit_zero]
    refine ⟨.inr ⟨qCode_mem a,ha⟩,.inl rfl,?_⟩
    rw [cut_add_zero (rationalCut_mem a)]
    exact (rationalCut_has _ _).mpr ra
  · obtain ⟨a,ha,ra⟩ := numerical_cut_round r xR
    refine ⟨cp 0 (EncodeCredit a),?_⟩
    unfold LegalCredit
    simp only [lo_cp,hi_cp,encodeCredit_val,announcedCredit_code,announcedCredit_zero]
    refine ⟨.inl rfl,.inr ⟨qCode_mem a,ha⟩,?_⟩
    rw [cutAdd_comm (numerical_zero M) (rationalCut_mem a),cut_add_zero (rationalCut_mem a)]
    exact (rationalCut_has _ _).mpr ra
  · refine ⟨cp (EncodeCredit a) (EncodeCredit b),?_⟩
    unfold LegalCredit
    simp only [lo_cp,hi_cp,encodeCredit_val,announcedCredit_code]
    refine ⟨.inr ⟨qCode_mem a,ha⟩,.inr ⟨qCode_mem b,hb⟩,?_⟩
    rw [cut_add_rational]
    exact (rationalCut_has _ _).mpr lt

theorem legal_choice_exists {g : M.obj} {n i h : N M} {x : Real M}
    (l : LegalCredit M g n x i h) : ∃ b, LegalChoice h b := by
  by_cases a : lo h = 0
  · by_cases b : hi h = 0
    · have q := l.2.2
      rw [a,b,announcedCredit_zero,cut_add_zero (numerical_zero M)] at q
      exact (M.empty_spec _ q).elim
    · exact ⟨1,.inr ⟨rfl,b⟩⟩
  · exact ⟨0,.inl ⟨rfl,a⟩⟩

theorem legal_choice_preserves_capacity {g : M.obj} {n i h b : N M} {x : Real M}
    (l : LegalCredit M g n x i h) (d : LegalChoice h b) :
    M.mem (PickCredit h b).v (PositiveQ M) ∧
      M.mem (PickCredit h b).v (TapeMassAt M g (S n) (ChildTape M x n b)) := by
  rcases d with ⟨rfl,e⟩|⟨rfl,e⟩
  · rw [PickCredit,ite_eq_left rfl]
    exact l.1.resolve_left e
  · rw [PickCredit,ite_eq_right (@nz M)]
    exact l.2.1.resolve_left e

def AtCredit (initial : N M) (p q : Fn M) (n : N M) :=
  if n = 0 then initial else PickCredit (p (pred n)) (q (pred n))

theorem numAtCredit (initial : N M) {p q : Γ → Fn M} {n : Γ → N M}
    (dp : FnV C p) (dq : FnV C q) (dn : Num C n) :
    Num C (fun t => AtCredit initial (p t) (q t) (n t)) :=
  Num.cond (dn.eq (Num.const 0)) (Num.const initial)
    (numPickCredit (dp.call dn.pred) (dq.call dn.pred))

def CreditPlayLegal (M : Model.{u}) (g : M.obj) (initial : N M) (p q : Fn M) (n : N M) :=
  LegalCredit M g n (tape q) (AtCredit initial p q n) (p n) ∧ LegalChoice (p n) (q n)

def CreditPayoff (M : Model.{u}) (g A : M.obj) (initial : N M) (p q : Fn M) :=
  (∃ n : N M, (∀ j : N M, j < n → CreditPlayLegal M g initial p q j) ∧
    LegalCredit M g n (tape q) (AtCredit initial p q n) (p n) ∧ ¬ LegalChoice (p n) (q n)) ∨
  ((∀ n : N M, CreditPlayLegal M g initial p q n) ∧ M.mem (tape q).v A)

theorem dCreditPlayLegal (g : M.obj) (initial : N M) {p q : Γ → Fn M} {n : Γ → N M}
    (dp : FnV C p) (dq : FnV C q) (dn : Num C n) :
    D C (fun t => CreditPlayLegal M g initial (p t) (q t) (n t)) :=
  (dLegalCredit g dn (numAtCredit initial dp dq dn) (dp.call dn) dq.tape).and
    (dLegalChoice (dp.call dn) (dq.call dn))

theorem creditPayDef (g A : M.obj) (initial : N M) : IU821FO.PayDef M (CreditPayoff M g A initial) := by
  intro Γ C f k df dk
  let p := FnV.rd df
  let q := FnV.rd dk
  apply D.or
  · apply D.exN
    let n := Num.norm (V.last C)
    apply D.and
    · apply D.allN
      let j := Num.norm (V.last C.up)
      exact (j.lt n.up).imp (dCreditPlayLegal g initial p.up.up q.up.up j)
    · exact (dLegalCredit g n (numAtCredit initial p.up q.up n) (p.up.call n) q.up.tape).and
        (dLegalChoice (p.up.call n) (q.up.call n)).neg
  · apply D.and
    · apply D.allN
      exact dCreditPlayLegal g initial p.up q.up (Num.norm (V.last C))
    · exact q.tape.v.mem (V.const A)

theorem credit_game_determined (ad : AD M) (g A : M.obj) (initial : N M) :
    (∃ s, Inside s ∧ ∀ p q, Inside p → Inside q → IU821FO.PlaysI s p q → CreditPayoff M g A initial p q) ∨
    (∃ s, Inside s ∧ ∀ p q, Inside p → Inside q → IU821FO.PlaysII s p q → ¬ CreditPayoff M g A initial p q) :=
  IU821FO.determine ad (creditPayDef g A initial)

end IU862.Native.Arithmetic
end
