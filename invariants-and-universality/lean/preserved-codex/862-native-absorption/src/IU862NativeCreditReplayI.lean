import IU862NativeRationalCreditTree

/-! Model-coded replay of Player I's fixed strategy on a binary branch.
The repaired opponent always makes a legal selection whenever there is
one. Locality uses only the actual finite history, not an ambient play. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Arithmetic
open IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6500000
set_option maxRecDepth 7000

variable {Γ : Type u} {C : Ctx M Γ}

def RepairChoice (h b : N M) :=
  if LegalChoice h b then b else if lo h = 0 then 1 else 0

theorem numRepairChoice {h b : Γ → N M} (dh : Num C h) (db : Num C b) :
    Num C (fun t => RepairChoice (h t) (b t)) :=
  Num.cond (dLegalChoice dh db) db
    (Num.cond (dh.lo.eq (Num.const 0)) (Num.const 1) (Num.const 0))

theorem repairChoice_eq {h b : N M} (e : LegalChoice h b) : RepairChoice h b = b :=
  ite_eq_left e

theorem repairChoice_legal {h b : N M} (e : ∃ d, LegalChoice h d) :
    LegalChoice h (RepairChoice h b) := by
  unfold RepairChoice
  split
  · assumption
  · split
    · obtain ⟨d,g⟩ := e
      rcases g with ⟨_,g⟩|⟨_,g⟩
      · contradiction
      · exact .inr ⟨rfl,g⟩
    · exact .inl ⟨rfl,by assumption⟩

def ReplayBit (repair : Bool) (x : Real M) (n h : N M) :=
  if repair then RepairChoice h (bit x n) else bit x n

theorem numReplayBit (repair : Bool) {x : Γ → Real M} {n h : Γ → N M}
    (dx : RV C x) (dn : Num C n) (dh : Num C h) :
    Num C (fun t => ReplayBit repair (x t) (n t) (h t)) := by
  cases repair
  · exact dx.bit.call dn
  · exact numRepairChoice dh (dx.bit.call dn)

def ReplayAdvance (repair : Bool) (s : Fn M) (x : Real M) (n H : N M) :=
  let h := s (cp n H)
  cp H (cp h (ReplayBit repair x n h))

def ReplayHistory (repair : Bool) (s : Fn M) (x : Real M) :=
  iter 0 (ReplayAdvance repair s x)

def ReplayOffer (repair : Bool) (s : Fn M) (x : Real M) (n : N M) :=
  s (cp n (ReplayHistory repair s x n))

def ReplayAnswer (repair : Bool) (s : Fn M) (x : Real M) (n : N M) :=
  ReplayBit repair x n (ReplayOffer repair s x n)

theorem numReplayAdvance (repair : Bool) {s : Γ → Fn M} {x : Γ → Real M} {n H : Γ → N M}
    (ds : FnV C s) (dx : RV C x) (dn : Num C n) (dH : Num C H) :
    Num C (fun t => ReplayAdvance repair (s t) (x t) (n t) (H t)) :=
  let h := ds.call (dn.cp dH)
  dH.cp (h.cp (numReplayBit repair dx dn h))

theorem numReplayHistory (repair : Bool) {s : Γ → Fn M} {x : Γ → Real M} {n : Γ → N M}
    (ds : FnV C s) (dx : RV C x) (dn : Num C n) :
    Num C (fun t => ReplayHistory repair (s t) (x t) (n t)) :=
  Num.iter (s:=fun t => ReplayAdvance repair (s t) (x t))
    (Num.const 0) dn (numReplayAdvance repair ds.up.up dx.up.up
      (Num.norm (V.last C).up) (Num.norm (V.last C.up)))

theorem fnReplayHistory (repair : Bool) {s : Γ → Fn M} {x : Γ → Real M}
    (ds : FnV C s) (dx : RV C x) :
    FnV C (fun t => ReplayHistory repair (s t) (x t)) :=
  numReplayHistory repair ds.up dx.up (Num.norm (V.last C))

theorem fnReplayOffer (repair : Bool) {s : Γ → Fn M} {x : Γ → Real M}
    (ds : FnV C s) (dx : RV C x) :
    FnV C (fun t => ReplayOffer repair (s t) (x t)) :=
  let j := Num.norm (V.last C)
  ds.up.call (j.cp ((fnReplayHistory repair ds.up dx.up).call j))

theorem fnReplayAnswer (repair : Bool) {s : Γ → Fn M} {x : Γ → Real M}
    (ds : FnV C s) (dx : RV C x) :
    FnV C (fun t => ReplayAnswer repair (s t) (x t)) :=
  let j := Num.norm (V.last C)
  numReplayBit repair dx.up j ((fnReplayOffer repair ds.up dx.up).call j)

theorem replayAdvance_step (repair : Bool) {s : Fn M} (hs : Inside s) (x : Real M) :
    Step (ReplayAdvance repair s x) :=
  fun dn dH => numReplayAdvance repair (FnV.fixed hs) (RV.const x) dn dH

theorem replayHist_zero (repair : Bool) {s : Fn M} (hs : Inside s) (x : Real M) :
    ReplayHistory repair s x 0 = 0 := iter_zero _ (replayAdvance_step repair hs x)

theorem replayHist_succ (repair : Bool) {s : Fn M} (hs : Inside s) (x : Real M) (n : N M) :
    ReplayHistory repair s x (S n) = cp (ReplayHistory repair s x n)
      (cp (ReplayOffer repair s x n) (ReplayAnswer repair s x n)) :=
  iter_succ _ (replayAdvance_step repair hs x) _

theorem replayHist_in (repair : Bool) {s : Fn M} (hs : Inside s) (x : Real M) :
    Inside (ReplayHistory repair s x) :=
  (fnReplayHistory (C:=base M) repair (FnV.fixed hs) (RV.const x)).internal M.empty

theorem replayOffer_in (repair : Bool) {s : Fn M} (hs : Inside s) (x : Real M) :
    Inside (ReplayOffer repair s x) :=
  (fnReplayOffer (C:=base M) repair (FnV.fixed hs) (RV.const x)).internal M.empty

theorem replayAnswer_in (repair : Bool) {s : Fn M} (hs : Inside s) (x : Real M) :
    Inside (ReplayAnswer repair s x) :=
  (fnReplayAnswer (C:=base M) repair (FnV.fixed hs) (RV.const x)).internal M.empty

theorem replay_follows (repair : Bool) {s : Fn M} (hs : Inside s) (x : Real M) :
    IU821FO.PlaysI s (ReplayOffer repair s x) (ReplayAnswer repair s x) := by
  intro n
  rw [hist_calc (replayOffer_in repair hs x) (replayAnswer_in repair hs x)
    (replayHist_in repair hs x) (replayHist_zero repair hs x) (replayHist_succ repair hs x)]
  rfl

theorem replayAnswer_raw (s : Fn M) (x : Real M) : ReplayAnswer false s x = bit x := rfl

theorem replay_raw_tape (s : Fn M) (x : Real M) : tape (ReplayAnswer false s x) = x := by
  rw [replayAnswer_raw]
  exact Real.by_bit (fun j => ((bitIn x).bit_tape j).trans (bit_bool _ _))

def CreditStrategyI (M : Model.{u}) (g A : M.obj) (initial : N M) (s : Fn M) :=
  ∀ p q, Inside p → Inside q → IU821FO.PlaysI s p q → CreditPayoff M g A initial p q

theorem repaired_replay_all_legal {g A : M.obj} {initial : N M} {s : Fn M}
    (hs : Inside s) (w : CreditStrategyI M g A initial s) (x : Real M) :
    ∀ n, CreditPlayLegal M g initial (ReplayOffer true s x) (ReplayAnswer true s x) n := by
  rcases w _ _ (replayOffer_in true hs x) (replayAnswer_in true hs x) (replay_follows true hs x) with
    ⟨n,_,a,b⟩ | ⟨c,_⟩
  · exact (b (repairChoice_legal (legal_choice_exists a))).elim
  · exact c

theorem raw_replay_in_event {g A : M.obj} {initial : N M} {s : Fn M}
    (hs : Inside s) (w : CreditStrategyI M g A initial s) (x : Real M)
    (a : ∀ n, CreditPlayLegal M g initial (ReplayOffer false s x) (ReplayAnswer false s x) n) :
    M.mem x.v A := by
  rcases w _ _ (replayOffer_in false hs x) (replayAnswer_in false hs x) (replay_follows false hs x) with
    ⟨n,_,_,b⟩ | ⟨_,c⟩
  · exact (b (a n).2).elim
  · rwa [replay_raw_tape] at c


def AcceptedPrefix (s : Fn M) (n : N M) (x : Real M) :=
  ∀ j, j < n → LegalChoice (ReplayOffer false s x j) (bit x j)

theorem dAcceptedPrefix {s : Γ → Fn M} {n : Γ → N M} {x : Γ → Real M}
    (ds : FnV C s) (dn : Num C n) (dx : RV C x) :
    D C (fun t => AcceptedPrefix (s t) (n t) (x t)) := by
  apply D.allN
  let j := Num.norm (V.last C)
  exact (j.lt dn.up).imp (dLegalChoice ((fnReplayOffer false ds.up dx.up).call j) (dx.up.bit.call j))

theorem accepted_prefix_step {s : Fn M} {x : Real M} {n : N M} :
    AcceptedPrefix s (S n) x ↔ AcceptedPrefix s n x ∧ LegalChoice (ReplayOffer false s x n) (bit x n) := by
  constructor
  · exact fun d => ⟨fun j h => d j (ltS.mpr (.inr h)),d _ (next _)⟩
  · intro d j e
    rcases ltS.mp e with rfl | h
    · exact d.2
    · exact d.1 j h

theorem accepted_prefix_down {s : Fn M} {x : Real M} {i j : N M} (h : i ≤ j)
    (d : AcceptedPrefix s j x) : AcceptedPrefix s i x :=
  fun n hn => d n (tll hn h)

theorem replayHistory_local (repair : Bool) {s : Fn M} (hs : Inside s) (x y : Real M) (n : N M) :
    TapePrefix M n x y → ReplayHistory repair s x n = ReplayHistory repair s y n := by
  apply D.ind (r:=fun n => TapePrefix M n x y →
    ReplayHistory repair s x n = ReplayHistory repair s y n) _ _ _ n
  · let j := Num.norm (V.root M)
    exact (dTapePrefix j (RV.const x) (RV.const y)).imp
      ((numReplayHistory repair (FnV.fixed hs) (RV.const x) j).eq
       (numReplayHistory repair (FnV.fixed hs) (RV.const y) j))
  · intro _
    rw [replayHist_zero repair hs x,replayHist_zero repair hs y]
  · intro k ih h
    have e := ih (tape_prefix_lower h ((.inr (next k))))
    rw [replayHist_succ repair hs x,replayHist_succ repair hs y]
    simp only [ReplayAnswer,ReplayOffer,ReplayBit,e,h k (next k)]

theorem replayOffer_local (repair : Bool) {s : Fn M} (hs : Inside s) {x y : Real M} {n : N M}
    (h : TapePrefix M n x y) : ReplayOffer repair s x n = ReplayOffer repair s y n := by
  rw [ReplayOffer,ReplayOffer,replayHistory_local repair hs x y n h]

theorem accepted_prefix_local {s : Fn M} (hs : Inside s) {x y : Real M} {n : N M}
    (h : TapePrefix M n x y) : AcceptedPrefix s n x ↔ AcceptedPrefix s n y := by
  have forms (j : N M) (b : j < n) := replayOffer_local false hs (tape_prefix_lower h
    ((total j n).resolve_right fun u => ir _ (trans b u)))
  exact ⟨fun t j h' => forms j h' ▸ h j h' ▸ t j h',
    fun t j h' => (forms j h').symm ▸ (h j h').symm ▸ t j h'⟩

theorem replayHistory_repair {s : Fn M} (hs : Inside s) (x : Real M) (n : N M) :
    AcceptedPrefix s n x → ReplayHistory false s x n = ReplayHistory true s x n := by
  apply D.ind (r:=fun j => AcceptedPrefix s j x → ReplayHistory false s x j = ReplayHistory true s x j) _ _ _ n
  · let j := Num.norm (V.root M)
    exact (dAcceptedPrefix (FnV.fixed hs) j (RV.const x)).imp
      ((numReplayHistory false (FnV.fixed hs) (RV.const x) j).eq
       (numReplayHistory true (FnV.fixed hs) (RV.const x) j))
  · intro _
    rw [replayHist_zero false hs x,replayHist_zero true hs x]
  · intro j h c
    have a := accepted_prefix_step.mp c
    have e := h a.1
    rw [replayHist_succ false hs x,replayHist_succ true hs x]
    have q : ReplayOffer false s x j = ReplayOffer true s x j := by unfold ReplayOffer; rw [e]
    have b : ReplayAnswer true s x j = ReplayAnswer false s x j :=
      repairChoice_eq (q ▸ a.2)
    rw [e,q,b]

theorem replay_before_repair {s : Fn M} (hs : Inside s) {x : Real M} {n : N M}
    (h : AcceptedPrefix s n x) :
    ∀ j, j < n →
      ReplayOffer false s x j = ReplayOffer true s x j ∧ ReplayAnswer false s x j = ReplayAnswer true s x j := by
  have hv Hist (R : Bool) := hist_calc (replayOffer_in R hs x) (replayAnswer_in R hs x)
    (replayHist_in R hs x) (replayHist_zero R hs x) (replayHist_succ R hs x) Hist
  exact (history_exact (replayOffer_in false hs x) (replayAnswer_in false hs x)
    (replayOffer_in true hs x) (replayAnswer_in true hs x) n).mp
    ((hv n false).trans ((replayHistory_repair hs x n h).trans (hv n true).symm))

theorem replayAtCredit_eq {initial : N M} {s : Fn M} (hs : Inside s) {x : Real M} {n : N M}
    (h : AcceptedPrefix s n x) :
    AtCredit initial (ReplayOffer false s x) (ReplayAnswer false s x) n =
      AtCredit initial (ReplayOffer true s x) (ReplayAnswer true s x) n := by
  rcases casesN n with rfl | ⟨j,rfl⟩
  · simp only [AtCredit,ite_true]
  · simp only [AtCredit,sn,ite_false,pred_s,
      (replay_before_repair hs h j (next j)).1,(replay_before_repair hs h j (next j)).2]

theorem raw_replay_legal_offer {g A : M.obj} {initial : N M} {s : Fn M}
    (p : ProjectiveCylinders M (NumberCuts M) (CutOne M) (CutOperator M false) g)
    (hs : Inside s) (w : CreditStrategyI M g A initial s) (x : Real M) (n : N M)
    (a : AcceptedPrefix s n x) :
    LegalCredit M g n x (AtCredit initial (ReplayOffer false s x) (ReplayAnswer false s x) n)
      (ReplayOffer false s x n) := by
  have t := (repaired_replay_all_legal hs w x n).1
  have pp : TapePrefix M n x (tape (ReplayAnswer true s x)) := by
    intro j e
    rw [(replayAnswer_in true hs x).bit_tape,← (replay_before_repair hs a j e).2,
      replayAnswer_raw,bit_bool]
  have h : ReplayOffer false s x n = ReplayOffer true s x n := by
    unfold ReplayOffer
    rw [replayHistory_repair hs x n a]
  rw [h,replayAtCredit_eq hs a]
  unfold LegalCredit EligibleCredit TapeMassAt at t ⊢
  rw [p.2.2.1 _ _ _ (child_prefix_succ (b:=0) pp),p.2.2.1 _ _ _ (child_prefix_succ (b:=1) pp)]
  exact t

theorem accepted_branch_wins {g A : M.obj} {initial : N M} {s : Fn M}
    (p : ProjectiveCylinders M (NumberCuts M) (CutOne M) (CutOperator M false) g)
    (hs : Inside s) (w : CreditStrategyI M g A initial s) (x : Real M)
    (a : ∀ n, AcceptedPrefix s n x) : M.mem x.v A := by
  apply raw_replay_in_event hs w x
  intro n
  exact ⟨by rw [replay_raw_tape]; exact raw_replay_legal_offer p hs w x n (a n),
    (accepted_prefix_step.mp (a (S n))).2⟩

end IU862.Native.Arithmetic
end
