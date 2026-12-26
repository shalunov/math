import IU862NativeCreditJoinNode
import J821Runs

/-! A fixed internal second-player strategy has an internally coded
response to every coded offer stream. A legal move on a legal common
prefix must receive a legal answer from a winning strategy. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Arithmetic
open IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6600000
set_option maxRecDepth 6900

variable {Γ : Type u} {C : Ctx M Γ}

theorem numCreditResponse {s : Γ → Fn M} {n H h : Γ → N M}
    (ds : FnV C s) (dn : Num C n) (dH : Num C H) (dh : Num C h) :
    Num C (fun t => IU821FO.moveII (s t) (n t) (H t) (h t)) :=
  ds.call ((dn.cp dH).cp dh)

theorem creditResponse_in {s : Fn M} (hs : Inside s) (n H : N M) :
    Inside (IU821FO.moveII s n H) :=
  graph_exists (numCreditResponse (FnV.fixed hs) (Num.const n) (Num.const H) (Num.norm (V.root M)))

theorem credit_runII_unique {s p q : Fn M} (hs : Inside s) (hp : Inside p) (hq : Inside q)
    (w : IU821FO.PlaysII s p q) : q = IU821FO.runII s p := by
  have uniq (n : N M) : history p q n = IU821FO.stateII s p n := by
    apply D.ind (r:=fun i => history p q i = IU821FO.stateII s p i) _ _ _ n
    · let j := Num.norm (V.root M)
      exact (Num.history (FnV.fixed hp) (FnV.fixed hq) j).eq
        (IU821FO.codeII hs (FnV.fixed hp) j)
    · rw [hist_zero hp hq,IU821FO.stateII,iter_zero _ (IU821FO.stII hs hp)]
    · intro j ih
      rw [hist_s hp hq,IU821FO.stateII,iter_succ _ (IU821FO.stII hs hp),w j,ih]
      rfl
  funext j
  rw [w j,uniq j]
  rfl

theorem credit_at_prefix {p p' q q' : Fn M} {initial n : N M}
    (e : ∀ i, i < n → p i = p' i ∧ q i = q' i) :
    AtCredit initial p q n = AtCredit initial p' q' n := by
  rcases casesN n with rfl | ⟨j,rfl⟩
  · simp only [AtCredit,ite_true]
  · simp only [AtCredit,sn,ite_false,pred_s,(e j (next j)).1,(e j (next j)).2]

theorem legal_credit_tape_prefix {g : M.obj} {n i h : N M} {x y : Real M}
    (p : ProjectiveCylinders M (NumberCuts M) (CutOne M) (CutOperator M false) g)
    (l : TapePrefix M n x y) :
    LegalCredit M g n x i h ↔ LegalCredit M g n y i h := by
  unfold LegalCredit EligibleCredit TapeMassAt
  rw [p.2.2.1 _ _ _ (child_prefix_succ (b:=0) l),p.2.2.1 _ _ _ (child_prefix_succ (b:=1) l)]

theorem playLegal_same_through {g : M.obj} {p p' q q' : Fn M} {i n : N M}
    (cap : ProjectiveCylinders M (NumberCuts M) (CutOne M) (CutOperator M false) g)
    (hq : Inside q) (hq' : Inside q')
    (e : ∀ j, j ≤ n → p j = p' j ∧ q j = q' j) :
    CreditPlayLegal M g i p q n ↔ CreditPlayLegal M g i p' q' n := by
  have pre : TapePrefix M n (tape q) (tape q') := fun j d => by
    rw [hq.bit_tape,hq'.bit_tape,(e j (.inr d)).2]
  unfold CreditPlayLegal
  rw [legal_credit_tape_prefix cap pre,credit_at_prefix (fun j h => e j (.inr h)),
    (e n (IU823FO.refl n)).1,(e n (IU823FO.refl n)).2]

def ReplaceOffer (p : Fn M) (n h : N M) (j : N M) :=
  if j = n then h else p j

theorem replaceOffer_in {p : Fn M} (hp : Inside p) (n h : N M) :
    Inside (ReplaceOffer p n h) := by
  apply graph_exists
  let j := Num.norm (V.root M)
  exact Num.cond (j.eq (Num.const n)) (Num.const h) ((FnV.fixed hp).call j)

def CreditStrategyII (M : Model.{u}) (g A : M.obj) (initial : N M) (s : Fn M) :=
  ∀ p q, Inside p → Inside q → IU821FO.PlaysII s p q → ¬ CreditPayoff M g A initial p q

theorem replyLegal_from_winning {g A : M.obj} {initial n : N M} {s p q : Fn M}
    (cap : ProjectiveCylinders M (NumberCuts M) (CutOne M) (CutOperator M false) g)
    (hs : Inside s) (hp : Inside p) (hq : Inside q) (follows : IU821FO.PlaysII s p q)
    (wins : CreditStrategyII M g A initial s) (ok : ∀ j, j < n → CreditPlayLegal M g initial p q j) :
    ReplyLegal M g n (tape q) (AtCredit initial p q n) (IU821FO.moveII s n (history p q n)) := by
  intro h legal
  let p' := ReplaceOffer p n h
  let q' := IU821FO.runII s p'
  have pi := replaceOffer_in hp n h
  have qi := IU821FO.runII_in hs pi
  have ppre : ∀ j : N M, j < n → p j = p' j := by
    intro j l
    change p j = ReplaceOffer p n h j
    rw [ReplaceOffer,ite_eq_right (ne_of_lt l)]
  have qpre : ∀ j : N M, j < n → q j = q' j := by
    rw [credit_runII_unique hs hp hq follows]
    exact fun j h => IU821FO.II_causal hs hp pi (fun k b => ppre k (tll b (Sle.mpr h)))
  have e : p' n = h := ite_eq_left rfl
  have H : history p q n = IU821FO.stateII s p' n := by
    rw [credit_runII_unique hs hp hq follows,IU821FO.histII hs hp]
    exact IU821FO.stateII_pre hs hp pi ppre
  have qn : q' n = IU821FO.moveII s n (history p q n) h := by
    change IU821FO.moveII s n (IU821FO.stateII s p' n) (p' n) = _
    rw [H,e]
  have prf : TapePrefix M n (tape q) (tape q') := fun j d => by
    rw [hq.bit_tape,qi.bit_tape,qpre j d]
  have l : LegalCredit M g n (tape q') (AtCredit initial p' q' n) (p' n) := by
    rw [e,← credit_at_prefix (fun j l => ⟨ppre j l,qpre j l⟩)]
    exact (legal_credit_tape_prefix cap prf).mp legal
  apply Classical.byContradiction
  intro no
  apply wins p' q' pi qi (IU821FO.playsII hs pi)
  refine .inl ⟨n,?_,l,?_⟩
  · intro j b
    exact (playLegal_same_through cap hq qi (fun k e =>
      ⟨ppre k (llt e b),qpre k (llt e b)⟩)).mp (ok j b)
  · rwa [e,qn]

end IU862.Native.Arithmetic
end
