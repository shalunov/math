import IUGregoryActualCollapseBorelConditions
import IUGregoryAnalyticCommitments

namespace InvariantsUniversality.GregoryCollapse
open Set Function EastonGround
open InvariantsUniversality.GregoryFragment InvariantsUniversality.HomogeneousHost
open scoped Classical
universe commitU commitIndexU

namespace CollapseCondition
variable {D : Type commitU} {g : D→Cantor} {F : Set ForbiddenCylinder}

theorem collapseRoSet_iInfAny {I : Type commitIndexU}
    (B : I→PosetRO (CollapseCondition D)) (p : CollapseCondition D) :
    p∈roSet (⨅ i,B i) ↔ ∀ i,p∈roSet (B i) := by
  simp only [←condition_le_iff,le_iInf_iff]

theorem empty_maximal (q : CollapseCondition D) :
    q≤(empty : CollapseCondition D) :=
  ⟨Nat.zero_le _,fun i=>Fin.elim0 i⟩

theorem empty_forces_iff_top (b : PosetRO (CollapseCondition D)) :
    (empty : CollapseCondition D)∈roSet b ↔ b=⊤ := by
  constructor
  · intro h
    apply eq_top_of_all_roSet
    intro q
    exact (b : LowerSet (CollapseCondition D)).lower (empty_maximal q) h
  · rintro rfl
    exact roSet_top _

theorem literalBorelForcesTop_iff_actualEmpty [Infinite D] (g : D→Cantor)
    (c : EnumerationTest) :
    enumerationBooleanValue (groundBitEvent g) c=⊤ ↔
      c.forces g (empty : CollapseCondition D).read :=
  (empty_forces_iff_top _).symm.trans
    (actualCollapse_borel_forcing_exact g c empty)



def CommitmentDigit (C : CommitmentTape g F) (p : CollapseCondition D) (i d : ℕ) : Prop :=
  ∃ w,C.asks p.width p.read w ∧ ∃ hi : i<w.length,w[i]'hi=d

theorem commit_asks_down (C : CommitmentTape g F) {p q : CollapseCondition D} (h : q≤p)
    {w : List ℕ} (hw : C.asks p.width p.read w) :
    C.asks q.width q.read w := by
  obtain ⟨hl,e⟩ := h
  apply C.persist hl q.read w q.faithful
  have eq : q.read ∘ Fin.castLE hl=p.read := funext e
  rw [eq]
  exact hw

theorem commitDigit_down (C : CommitmentTape g F) {p q : CollapseCondition D} (h : q≤p)
    {i d : ℕ} : CommitmentDigit C p i d → CommitmentDigit C q i d := by
  rintro ⟨w,hw,hD⟩
  exact ⟨w,commit_asks_down C h hw,hD⟩

def witnessDigitEvent (C : CommitmentTape g F) (i d : ℕ) : PosetRO (CollapseCondition D) :=
  regularOpenOfLower {p | CommitmentDigit C p i d}
    (fun _ _ h hp=>commitDigit_down C h hp)

theorem witnessDigitEvent_read (C : CommitmentTape g F) (i d : ℕ) (p : CollapseCondition D) :
    p∈roSet (witnessDigitEvent C i d) ↔
      ∀ q≤p,∃ r≤q,CommitmentDigit C r i d :=
  mem_regularOpenOfLower _ _ _

theorem commitDigit_to_event (C : CommitmentTape g F) {i d : ℕ} {p : CollapseCondition D}
    (h : CommitmentDigit C p i d) : p∈roSet (witnessDigitEvent C i d) :=
  (witnessDigitEvent_read C i d p).mpr (fun q hq=>⟨q,le_rfl,commitDigit_down C hq h⟩)

theorem witnessDigitEvent_exact_at_commitment (C : CommitmentTape g F)
    {p : CollapseCondition D} {w : List ℕ} (hw : C.asks p.width p.read w)
    {i d : ℕ} (hi : i<w.length) :
    p∈roSet (witnessDigitEvent C i d) ↔ w[i]'hi=d := by
  constructor
  · intro h
    obtain ⟨q,hqp,v,hv,hvi,eq⟩ := (witnessDigitEvent_read C i d p).mp h p le_rfl
    exact (C.agree q.faithful (commit_asks_down C hqp hw) hv i hi hvi).trans eq
  · intro h
    exact commitDigit_to_event C ⟨w,hw,hi,h⟩

theorem witnessDigitEvent_partition (C : CommitmentTape g F) (i : ℕ) :
    (⨆ d : ℕ,witnessDigitEvent C i d)=⊤ ∧
      ∀ d e : ℕ,d≠e→Disjoint (witnessDigitEvent C i d) (witnessDigitEvent C i e) := by
  constructor
  · apply eq_top_of_all_roSet
    intro p
    apply (roSet_iSup_any _ p).mpr
    intro q _
    obtain ⟨m,hm,t,w,ht,eq,L,hw⟩ := C.dense q.read q.faithful (i+1)
    let r : CollapseCondition D := ⟨m,t,ht⟩
    have hr : r≤q := ⟨hm,congrFun eq⟩
    have hi : i<w.length := (Nat.lt_succ_self i).trans_le L
    exact ⟨r,hr,w[i]'hi,commitDigit_to_event C ⟨w,hw,hi,rfl⟩⟩
  · intro d e hde
    apply disjoint_iff_inf_le.mpr
    change ∀ p,p∈roSet (witnessDigitEvent C i d⊓witnessDigitEvent C i e)→
      p∈roSet (⊥ : PosetRO (CollapseCondition D))
    intro p hp
    obtain ⟨hd,he⟩ := (roSet_inf _ _ _).mp hp
    obtain ⟨q,hqp,w,hw,hidx,v⟩ := (witnessDigitEvent_read C i d p).mp hd p le_rfl
    have hR : q∈roSet (witnessDigitEvent C i e) :=
      (witnessDigitEvent C i e : LowerSet (CollapseCondition D)).lower hqp he
    have hE := (witnessDigitEvent_exact_at_commitment C hw hidx).mp hR
    exact (hde (v.symm.trans hE)).elim

def forbiddenBooleanProbe (C : CommitmentTape g F) (b : ForbiddenCylinder) :
    PosetRO (CollapseCondition D) :=
  (⨅ i : Fin b.width,⨅ j : Fin b.width,
    if b.bits i j then groundBitEvent g i.val j.val else (groundBitEvent g i.val j.val)ᶜ)⊓
    (⨅ i : Fin b.width,witnessDigitEvent C i.val (b.digits i))

theorem forbiddenBooleanProbe_eq_bot [Infinite D] (C : CommitmentTape g F)
    {b : ForbiddenCylinder} (hb : b∈F) :
    forbiddenBooleanProbe C b=⊥ := by
  apply Heyting.Regular.coe_injective
  ext p
  change p∈roSet (forbiddenBooleanProbe C b) ↔ p∈roSet (⊥ : PosetRO (CollapseCondition D))
  refine ⟨fun hp=>?_,fun h=>(roSet_bot _ h).elim⟩
  obtain ⟨q,hqp,hn⟩ := dense_width b.width p
  obtain ⟨m,hm,t,w,ht,eq,L,hw⟩ := C.dense q.read q.faithful b.width
  let r : CollapseCondition D := ⟨m,t,ht⟩
  have hrq : r≤q := ⟨hm,congrFun eq⟩
  have hOld : b.width≤r.width := (Nat.le_of_lt hn).trans hm
  have hpR : r∈roSet (forbiddenBooleanProbe C b) :=
    (forbiddenBooleanProbe C b : LowerSet (CollapseCondition D)).lower (hrq.trans hqp) hp
  obtain ⟨hBits,hDigits⟩ := (roSet_inf _ _ _).mp hpR
  apply False.elim
  apply C.avoids ht hw b hb hOld L
  refine ⟨fun i j=>?_,fun i=>?_⟩
  · have he := (collapseRoSet_iInfAny _ r).mp ((collapseRoSet_iInfAny _ r).mp hBits i) j
    exact (groundSignedBit_exact_of_old g (i.isLt.trans_le hOld) (b.bits i j)).mp he
  · exact (witnessDigitEvent_exact_at_commitment C hw (i.isLt.trans_le L)).mp
      ((collapseRoSet_iInfAny _ r).mp hDigits i)

end CollapseCondition

#print axioms CollapseCondition.witnessDigitEvent_partition
#print axioms CollapseCondition.forbiddenBooleanProbe_eq_bot

end InvariantsUniversality.GregoryCollapse
