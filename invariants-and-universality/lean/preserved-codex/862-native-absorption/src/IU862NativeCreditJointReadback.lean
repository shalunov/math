import IU862NativeCreditJointRun

/-! Exact play, history, credit and word readbacks of the simultaneous
numeric recursion. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Arithmetic
open IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6800000
set_option maxRecDepth 7000

variable {Γ : Type u} {C : Ctx M Γ}

structure JointGame (M : Model.{u}) where
  cylinder : M.obj
  left : Fn M
  right : Fn M
  first : N M
  second : N M
  left_in : Inside left
  right_in : Inside right

def JointGame.st (J : JointGame M) := JointRun M J.cylinder J.left J.right J.first J.second
def JointGame.hist (J : JointGame M) (side : Bool) (n : N M) := SeqHist side (J.st n)
def JointGame.word (J : JointGame M) (n : N M) := SeqWord (J.st n)
def JointGame.credit (J : JointGame M) (side : Bool) (n : N M) := SeqCredit side (J.st n)
def JointGame.tapeAt (J : JointGame M) (n : N M) := SeqWordTape (J.word n)
def JointGame.best (J : JointGame M) (n : N M) := PairMin M J.cylinder J.left J.right n (J.st n)
def JointGame.offer (J : JointGame M) (side : Bool) (n : N M) :=
  if side then lo (J.best n) else hi (J.best n)
def JointGame.strategy (J : JointGame M) (side : Bool) :=
  if side then J.left else J.right
def JointGame.init (J : JointGame M) (side : Bool) :=
  if side then J.first else J.second
def JointGame.answer (J : JointGame M) (side : Bool) (n : N M) :=
  IU821FO.moveII (J.strategy side) n (J.hist side n) (J.offer side n)
def JointGame.good (J : JointGame M) (n : N M) :=
  PairFits M J.cylinder J.left J.right n (J.st n) (J.best n)

theorem JointGame.numSt (J : JointGame M) {n : Γ → N M} (dn : Num C n) :
    Num C (fun t => J.st (n t)) :=
  numJointRun J.cylinder J.left_in J.right_in J.first J.second dn

theorem JointGame.numHist (J : JointGame M) (side : Bool) {n : Γ → N M} (dn : Num C n) :
    Num C (fun t => J.hist side (n t)) := numSeqHist side (J.numSt dn)

theorem JointGame.numWord (J : JointGame M) {n : Γ → N M} (dn : Num C n) :
    Num C (fun t => J.word (n t)) := numSeqWord (J.numSt dn)

theorem JointGame.numCredit (J : JointGame M) (side : Bool) {n : Γ → N M} (dn : Num C n) :
    Num C (fun t => J.credit side (n t)) := numSeqCredit side (J.numSt dn)

theorem JointGame.numBest (J : JointGame M) {n : Γ → N M} (dn : Num C n) :
    Num C (fun t => J.best (n t)) :=
  numPairMin J.cylinder (FnV.fixed J.left_in) (FnV.fixed J.right_in) dn (J.numSt dn)

theorem JointGame.numOffer (J : JointGame M) (side : Bool) {n : Γ → N M} (dn : Num C n) :
    Num C (fun t => J.offer side (n t)) := by cases side; exact (J.numBest dn).hi; exact (J.numBest dn).lo

theorem JointGame.strategy_in (J : JointGame M) (side : Bool) : Inside (J.strategy side) := by
  cases side; exact J.right_in; exact J.left_in

theorem JointGame.numAnswer (J : JointGame M) (side : Bool) {n : Γ → N M} (dn : Num C n) :
    Num C (fun t => J.answer side (n t)) :=
  numCreditResponse (FnV.fixed (J.strategy_in side)) dn (J.numHist side dn) (J.numOffer side dn)

theorem JointGame.hist_in (J : JointGame M) (side : Bool) : Inside (J.hist side) :=
  graph_exists (J.numHist side (Num.norm (V.root M)))
theorem JointGame.offer_in (J : JointGame M) (side : Bool) : Inside (J.offer side) :=
  graph_exists (J.numOffer side (Num.norm (V.root M)))
theorem JointGame.answer_in (J : JointGame M) (side : Bool) : Inside (J.answer side) :=
  graph_exists (J.numAnswer side (Num.norm (V.root M)))

theorem JointGame.dGood (J : JointGame M) {n : Γ → N M} (dn : Num C n) :
    D C (fun t => J.good (n t)) :=
  dPairFits J.cylinder (FnV.fixed J.left_in) (FnV.fixed J.right_in) dn (J.numSt dn) (J.numBest dn)

theorem JointGame.st0 (J : JointGame M) : J.st 0 = JointStateCode 0 0 J.first J.second 0 :=
  jointRun_zero J.cylinder J.left_in J.right_in _ _

theorem JointGame.stS (J : JointGame M) (n : N M) :
    J.st (S n) = JointStateCode
      (cp (J.hist true n) (cp (J.offer true n) (J.answer true n)))
      (cp (J.hist false n) (cp (J.offer false n) (J.answer false n)))
      (PickCredit (J.offer true n) (J.answer true n)) (PickCredit (J.offer false n) (J.answer false n))
      (SeqExtend n (J.word n) (J.answer true n)) :=
  jointRun_succ J.cylinder J.left_in J.right_in _ _ n

theorem JointGame.hist0 (J : JointGame M) (side : Bool) : J.hist side 0 = 0 := by
  unfold JointGame.hist
  rw [J.st0]
  cases side <;> simp

theorem JointGame.histS (J : JointGame M) (side : Bool) (n : N M) :
    J.hist side (S n) = cp (J.hist side n) (cp (J.offer side n) (J.answer side n)) := by
  unfold JointGame.hist
  rw [J.stS]
  cases side <;> simp only [seqHist_left,seqHist_right] <;> rfl

theorem JointGame.wordS (J : JointGame M) (n : N M) :
    J.word (S n) = SeqExtend n (J.word n) (J.answer true n) := by
  unfold JointGame.word; rw [J.stS,seqWord_code]; rfl

theorem JointGame.credit0 (J : JointGame M) (side : Bool) : J.credit side 0 = J.init side := by
  unfold JointGame.credit
  rw [J.st0]
  cases side <;> simp [JointGame.init]

theorem JointGame.creditS (J : JointGame M) (side : Bool) (n : N M) :
    J.credit side (S n) = PickCredit (J.offer side n) (J.answer side n) := by
  unfold JointGame.credit
  rw [J.stS]
  cases side <;> simp

theorem JointGame.hist_exact (J : JointGame M) (side : Bool) (n : N M) :
    history (J.offer side) (J.answer side) n = J.hist side n :=
  hist_calc (J.offer_in side) (J.answer_in side) (J.hist_in side) (J.hist0 side) (J.histS side) n

theorem JointGame.credit_exact (J : JointGame M) (side : Bool) (n : N M) :
    AtCredit (J.init side) (J.offer side) (J.answer side) n = J.credit side n := by
  rcases casesN n with rfl | ⟨j,rfl⟩
  · rw [J.credit0]; simp only [AtCredit,ite_true]
  · rw [J.creditS]; simp only [AtCredit,sn,ite_false,pred_s]

theorem JointGame.follows (J : JointGame M) (side : Bool) :
    IU821FO.PlaysII (J.strategy side) (J.offer side) (J.answer side) := by
  intro n
  rw [J.hist_exact]
  rfl

theorem JointGame.word_read (J : JointGame M) (n : N M) :
    ∀ j : N M, j < n → look (J.word n) j = J.answer true j := by
  apply D.ind (r:=fun n => ∀ j : N M, j < n → look (J.word n) j = J.answer true j) _ _ _ n
  · apply D.allN
    let j := Num.norm (V.last (base M))
    let n := (Num.norm (V.root M)).up
    exact (j.lt n).imp (((J.numWord n).look j).eq (J.numAnswer true j))
  · exact fun j a => (lt0 j a).elim
  · intro k ih j e
    rw [J.wordS,seqExtend_read _ _ _ e]
    rcases ltS.mp e with rfl|u
    · rw [ite_eq_right (ir _)]
    · rw [ite_eq_left u,ih j u]

theorem JointGame.tapeAt_succ (J : JointGame M) (n : N M) :
    TapePrefix M (S n) (J.tapeAt (S n)) (ChildTape M (J.tapeAt n) n (J.answer true n)) := by
  unfold JointGame.tapeAt
  rw [J.wordS]
  exact seqExtend_prefix _ _ _

theorem JointGame.good_fields (J : JointGame M) (n : N M) (a : J.good n) :
    LegalCredit M J.cylinder n (J.tapeAt n) (J.credit true n) (J.offer true n) ∧
    LegalCredit M J.cylinder n (J.tapeAt n) (J.credit false n) (J.offer false n) ∧
    LegalChoice (J.offer true n) (J.answer true n) ∧ LegalChoice (J.offer false n) (J.answer false n) ∧
    J.answer true n = J.answer false n ∧
    PairCreditSurplus M J.cylinder (S n) (ChildTape M (J.tapeAt n) n (J.answer true n))
      (PickCredit (J.offer true n) (J.answer true n)) (PickCredit (J.offer false n) (J.answer false n)) :=
  a

theorem JointGame.word_common_prefix (J : JointGame M) {n : N M}
    (h : ∀ j, j < n → J.good j) (side : Bool) :
    TapePrefix M n (J.tapeAt n) (tape (J.answer side)) := by
  intro j e
  rw [JointGame.tapeAt,seqWordTape_bit,J.word_read n j e,(J.answer_in side).bit_tape]
  cases side
  · exact congrArg bool (J.good_fields j (h j e)).2.2.2.2.1
  · rfl

theorem JointGame.legal_play_prefix (J : JointGame M)
    (cap : ProjectiveCylinders M (NumberCuts M) (CutOne M) (CutOperator M false) J.cylinder)
    {n : N M} (h : ∀ j, j < n → J.good j) (side : Bool) :
    ∀ j, j < n → CreditPlayLegal M J.cylinder (J.init side) (J.offer side) (J.answer side) j := by
  intro j d
  have e := J.good_fields j (h j d)
  have pre := J.word_common_prefix (fun i h' => h i (IU823FO.trans h' d)) side
  unfold CreditPlayLegal
  rw [J.credit_exact]
  cases side
  · exact ⟨(legal_credit_tape_prefix cap pre).mp e.2.1,e.2.2.2.1⟩
  · exact ⟨(legal_credit_tape_prefix cap pre).mp e.1,e.2.2.1⟩

end IU862.Native.Arithmetic
end
