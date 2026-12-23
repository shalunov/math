module

public import MarkedBanks
public import MarkedHistory

@[expose] public section

open Set Function Filter Topology TopologicalSpace
open scoped Topology

namespace InvariantsUniversality.MarkedCompact
open JPCube MarkedRoster

abbrev BankVars (n p : ℕ) := (Cell n ⊕ Fin p) ⊕ (Key n × ℕ)

noncomputable def stageEmbedding (n p M : ℕ) :
    Symbols n p (Fintype.card (Key n)*M) ↪ BankVars n p :=
  let e₁ := Equiv.sumCongr (Equiv.refl (Cell n))
    (finSumFinEquiv (m := p) (n := Fintype.card (Key n)*M)).symm
  let e₂ := Equiv.sumCongr (Equiv.refl (Cell n)) (Equiv.sumCongr (Equiv.refl (Fin p))
    (bankLabel n M).symm)
  let e₃ := (Equiv.sumAssoc (Cell n) (Fin p) (Key n × Fin M)).symm
  (e₁.trans (e₂.trans e₃)).toEmbedding.trans
    (Function.Embedding.sumMap (Function.Embedding.refl _) ((Function.Embedding.refl _).prodMap
      ⟨Fin.val,Fin.val_injective⟩))

@[simp] theorem stageEmbedding_cell (n p M : ℕ) (u : Cell n) :
    stageEmbedding n p M (Sum.inl u) = Sum.inl (Sum.inl u) := rfl

@[simp] theorem stageEmbedding_old (n p M : ℕ) (u : Fin p) :
    stageEmbedding n p M (Sum.inr (Fin.castAdd _ u)) = Sum.inl (Sum.inr u) := by
  have he : finSumFinEquiv.symm (Fin.castAdd (Fintype.card (Key n)*M) u) =
      Sum.inl u := by rw [← finSumFinEquiv_apply_left]; exact Equiv.symm_apply_apply _ _
  simp [stageEmbedding,he]

@[simp] theorem stageEmbedding_fresh (n p M : ℕ) (A : Key n) (j : Fin M) :
    stageEmbedding n p M (Sum.inr (Fin.natAdd p (bankLabel n M (A,j)))) = Sum.inr (A,j.val) := by
  have he : finSumFinEquiv.symm (Fin.natAdd p (bankLabel n M (A,j))) =
      Sum.inr (bankLabel n M (A,j)) := by rw [← finSumFinEquiv_apply_right]; exact Equiv.symm_apply_apply _ _
  simp [stageEmbedding,he]

structure Bank (n p : ℕ) where
  tailLength : ℕ
  stemLength : ℕ
  stems : Symbols n p (Fintype.card (Key n)*tailLength) → Fin stemLength → Bool

namespace Bank

noncomputable def toState {n p : ℕ} (b : Bank n p) : RunState n :=
  ⟨p,_,b.stemLength,b.stems,putBankFirst n b.tailLength⟩

def agrees {n p : ℕ} (b : Bank n p) (x : BankVars n p → Cantor) : Prop :=
  ∀ z k, x (stageEmbedding n p b.tailLength z) k.val = b.stems z k

@[simp] theorem past_toState {n p : ℕ} (b : Bank n p) : b.toState.past = p := rfl

@[simp] theorem width_toState {n p : ℕ} (b : Bank n p) :
    b.toState.width = Fintype.card (Key n)*b.tailLength := rfl

@[simp] theorem len_toState {n p : ℕ} (b : Bank n p) : b.toState.len = b.stemLength := rfl

theorem toState_sound {n p : ℕ} (b : Bank n p) (hM : 0 < b.tailLength) (hL : n < b.stemLength)
    (h : Injective b.stems) : b.toState.Sound :=
  ⟨Nat.mul_pos (key_card_pos n) hM,hL,h⟩

end Bank

theorem exists_bank {n : ℕ} (p : Program n) (hp : p.Valid)
    (mStart lStart : ℕ) (G : Set (ℕ → Cantor)) (ho : IsOpen G) (hd : Dense G)
    (O : Set (BankVars n (p.consumed n) → Cantor)) (hO : IsOpen O) (hOn : O.Nonempty) :
    ∃ b : Bank n (p.consumed n), mStart < b.tailLength ∧ lStart ≤ b.stemLength ∧
      n < b.stemLength ∧ Injective b.stems ∧
      (∃ x, b.agrees x) ∧
      ∀ x, b.agrees x → x ∈ O ∧
        ∀ w : OrderedCells n,
          MarkedSuffix.bankRead (p.oldEmbedding hp w) (cellKey (orderedRow w) n) x ∈ G := by
  classical
  obtain ⟨x,hx,F,N,hF⟩ := MarkedSuffix.finite_bank_suffix
    (p.oldEmbedding hp) (fun w : OrderedCells n => cellKey (orderedRow w) n)
    (fun _ => G) (fun _ => ho) (fun _ => hd) hO hOn
  let idx : BankVars n (p.consumed n) → ℕ := Sum.elim (fun _ => 0) Prod.snd
  let M := max mStart (F.sup idx) + 1
  let S := (Finset.univ : Finset (Symbols n (p.consumed n) (Fintype.card (Key n)*M))).image
    (x ∘ stageEmbedding n (p.consumed n) M)
  let L := max (max lStart N) (max (n+1) (sep S))
  let b : Bank n (p.consumed n) :=
    ⟨M,L,fun z k => x (stageEmbedding n (p.consumed n) M z) k.val⟩
  have hL (z z' : Symbols n (p.consumed n) (Fintype.card (Key n)*M)) (hne : z ≠ z') :
      ∃ j < L, x (stageEmbedding n (p.consumed n) M z) j ≠
        x (stageEmbedding n (p.consumed n) M z') j := by
    have hm (z) : x (stageEmbedding n (p.consumed n) M z) ∈ S :=
      Finset.mem_image_of_mem _ (Finset.mem_univ z)
    obtain ⟨j,hj,hh⟩ := sep_spec S _ (hm z) _ (hm z')
      (fun h => hne ((stageEmbedding n (p.consumed n) M).injective (hx h)))
    exact ⟨j,hj.trans_le (le_trans (le_max_right _ _) (le_max_right _ _)),hh⟩
  refine ⟨b,(Nat.lt_succ_of_le (le_max_left _ _)),(le_max_left _ _).trans (le_max_left _ _),
    (Nat.lt_succ_self _).trans_le ((le_max_left _ _).trans (le_max_right _ _)),?_ ,⟨x,fun _ _ => rfl⟩,?_⟩
  · intro z z' he
    by_contra hne
    obtain ⟨j,hj,hval⟩ := hL z z' hne
    exact hval (congrFun he ⟨j,hj⟩)
  · intro y hy
    apply hF y
    intro v hv
    have hM : idx v < M :=
      (Nat.lt_succ_of_le ((Finset.le_sup hv).trans (le_max_right _ _)))
    have hrep : ∃ q, stageEmbedding n (p.consumed n) M q = v := by
      cases v with
      | inl u =>
        cases u with
        | inl u => exact ⟨Sum.inl u,rfl⟩
        | inr j => exact ⟨Sum.inr (Fin.castAdd _ j),stageEmbedding_old _ _ _ _⟩
      | inr u =>
        exact ⟨Sum.inr (Fin.natAdd _ (bankLabel n M (u.1,⟨u.2,hM⟩))),
          stageEmbedding_fresh _ _ _ _ _⟩
    obtain ⟨q,rfl⟩ := hrep
    apply PiNat.mem_cylinder_iff.mpr
    intro j hj
    exact hy q ⟨j,hj.trans_le ((le_max_right _ _).trans (le_max_left _ _))⟩

namespace Program

def Matches {n : ℕ} (p : Program n) (r : Run) : Prop := ∀ i : Fin n, r.val i.val = p i

theorem match_consumed {n : ℕ} {p : Program n} {r : Run} (h : p.Matches r) {i : ℕ}
    (hi : i ≤ n) : p.consumed i = (r.val i).past := by
  induction i with
  | zero => simpa using r.property.1.symm
  | succ i ih =>
    have hilt : i < n := by omega
    rw [consumed_succ,ih (by omega),Run.next_past]
    have hh : p.room i = (r.val i).width := by
      rw [h ⟨i,hilt⟩]
      simp only [room,dite_eq_left hilt]
    simp [RunState.size,hh]

theorem match_schedule {n : ℕ} {p : Program n} (hp : p.Valid) {r : Run} (hm : p.Matches r)
    {i : ℕ} (hi : i ≤ n) : (p.slotSchedule hp).slot i = (Run.schedule r).slot i := by
  simp [slotSchedule,Run.schedule,match_consumed hm hi]

theorem match_reorder {n : ℕ} {p : Program n} (hp : p.Valid) {r : Run} (hm : p.Matches r)
    {j k : ℕ} (hj : j ≤ (p.slotSchedule hp).slot n)
    (h : (p.slotSchedule hp).address j = Sum.inr k)
    {a b : Row} (he : ∀ i < n, cellKey a i = cellKey b i) :
    reorder (p.slotSchedule hp) (p.packedPolicy hp) a k =
      reorder (Run.schedule r) (Run.policy r) b k := by
  let s := p.slotSchedule hp
  let t := Run.schedule r
  let i := s.blockNumber k
  have hi : i < n := Schedule.palette_block_lt h hj
  have haddr : t.address j = Sum.inr k :=
    (Schedule.address_eq_of_agree_through (fun _ hi => p.match_schedule hp hm hi) hj).symm.trans h
  have hAnch := Schedule.anchor_eq_of_agree_through (fun _ hi => p.match_schedule hp hm hi) hj
  have hb : t.blockNumber k = i := by
    change t.gapIndex k - 1 = s.gapIndex k - 1
    rw [Schedule.palette_index_anchor h,Schedule.palette_index_anchor haddr,hAnch]
  rw [packed_reorder_read p hp a k hi, Run.reorder_eq_read]
  change (p ⟨i,hi⟩).past + (p ⟨i,hi⟩).policyVal (cellKey a i) (k-(p ⟨i,hi⟩).past) =
    (r.val (t.blockNumber k)).past + (r.val (t.blockNumber k)).policyVal
      (cellKey b (t.blockNumber k)) (k-(r.val (t.blockNumber k)).past)
  rw [hb,he i hi,← hm ⟨i,hi⟩]

end Program

noncomputable def actualCellLift (a : fixedCarrier) (n : ℕ) (u : Cell n) : Cantor := by
  classical
  exact if h : ∃ j, orderedView a n j = u then a.val.val h.choose.val else RunState.paddedCell u

theorem actualCellLift_cell (a : fixedCarrier) (n : ℕ) (u : Cell n) :
    RunState.cell n (actualCellLift a n u) = u := by
  classical
  unfold actualCellLift
  split
  · rename_i h
    exact h.choose_spec
  · exact RunState.cell_padded u

theorem actualCellLift_used (a : fixedCarrier) (n : ℕ) (j : Fin (n+1)) :
    actualCellLift a n (orderedView a n j) = a.val.val j.val := by
  classical
  let h : ∃ i, orderedView a n i = orderedView a n j := ⟨j,rfl⟩
  have hEq : h.choose = j := (orderedView a n).injective h.choose_spec
  unfold actualCellLift
  rw [dite_eq_left h,hEq]

namespace Bank

noncomputable def readActual {n : ℕ} {p : Program n} (hp : p.Valid)
    (b : Bank n (p.consumed n)) (r : Run) (a : fixedCarrier) (z : BankVars n (p.consumed n)) :
    Cantor :=
  match z with
  | Sum.inl (Sum.inl u) => Run.dictionary r (actualCellLift a n u)
  | Sum.inl (Sum.inr j) => Run.palette r j.val
  | Sum.inr (A,j) =>
    if hj : j < b.tailLength then Run.palette r (p.consumed n + (bankLabel n b.tailLength (A,⟨j,hj⟩)).val)
    else (Run.assembly r a.val).val ((p.slotSchedule hp).slot n + 1 + j)

theorem readActual_agrees {n : ℕ} {p : Program n} (hp : p.Valid)
    (b : Bank n (p.consumed n)) (r : Run) (a : fixedCarrier)
    (hb : r.val n = b.toState) : b.agrees (readActual hp b r a) := by
  have readLeft (u : Cell n) (k : Fin b.stemLength) :
      Run.dictionary r (actualCellLift a n u) k.val = b.stems (Sum.inl u) k := by
    have hk : k.val < (r.val n).len := hb.symm ▸ k.isLt
    have H := Run.dictionary_matches r (actualCellLift a n u) n ⟨k.val,hk⟩
    have he : Run.dictionary r (actualCellLift a n u) k.val = (r.val n).readLeft u k.val := by
      simpa only [actualCellLift_cell,RunState.readLeft,dite_eq_left hk] using H
    rw [he,hb]
    change (if h : k.val < b.stemLength then b.stems (Sum.inl u) ⟨k.val,h⟩ else false) = _
    rw [dite_eq_left k.isLt]
  have readRight (j : Fin (p.consumed n + Fintype.card (Key n)*b.tailLength))
      (k : Fin b.stemLength) :
      Run.palette r j.val k.val = b.stems (Sum.inr j) k := by
    have hk : k.val < (r.val n).len := hb.symm ▸ k.isLt
    have hj : j.val < (r.val n).size := hb.symm ▸ j.isLt
    have H := Run.palette_matches r n ⟨j.val,hj⟩ ⟨k.val,hk⟩
    have he : Run.palette r j.val k.val = (r.val n).readRight j.val k.val := by
      simpa only [RunState.readRight,dite_eq_left hk,dite_eq_left hj] using H
    rw [he,hb]
    change (if hj : j.val < p.consumed n + Fintype.card (Key n)*b.tailLength then
      if hk : k.val < b.stemLength then b.stems (Sum.inr ⟨j.val,hj⟩) ⟨k.val,hk⟩ else false
      else false) = _
    rw [dite_eq_left j.isLt,dite_eq_left k.isLt]
  intro z k
  cases z with
  | inl u => simpa only [stageEmbedding_cell,readActual] using readLeft u k
  | inr j =>
    refine Fin.addCases ?_ ?_ j
    · intro u
      simpa only [stageEmbedding_old,readActual,Fin.val_castAdd] using readRight (Fin.castAdd _ u) k
    · intro j'
      obtain ⟨⟨A,l⟩,rfl⟩ := (bankLabel n b.tailLength).surjective j'
      simpa only [stageEmbedding_fresh,readActual,dite_eq_left l.isLt,Fin.val_natAdd] using
        readRight (Fin.natAdd _ (bankLabel n b.tailLength (A,l))) k

theorem readActual_assembly {n : ℕ} {p : Program n} (hp : p.Valid) (r : Run) (hm : p.Matches r)
    (b : Bank n (p.consumed n)) (hB : r.val n = b.toState) (a : fixedCarrier) :
    MarkedSuffix.bankRead (p.oldEmbedding hp (orderedView a n))
      (cellKey (orderedRow (orderedView a n)) n) (readActual hp b r a) =
      (Run.assembly r a.val).val := by
  let d := (p.slotSchedule hp).slot n
  let s := Run.schedule r
  let w := orderedView a n
  let key := cellKey (orderedRow w) n
  have heKey : key = cellKey a.val n := orderedView_cellKey a le_rfl
  have hD : d = s.slot n := p.match_schedule hp hm le_rfl
  funext j
  change readActual hp b r a (MarkedSuffix.bankReadIndex (p.oldEmbedding hp w) key j) =
    Run.labels r (compiledWord s (Run.policy r) a.val j)
  by_cases hj : j < d+1
  · have hj' : j ≤ d := Nat.le_of_lt_succ hj
    have hab := Schedule.address_eq_of_agree_through
      (fun _ hi => p.match_schedule hp hm hi) hj'
    rw [MarkedSuffix.bankReadIndex,dite_eq_left hj]
    change readActual hp b r a (Sum.inl (p.oldSymbol hp w ⟨j,hj⟩)) = _
    cases hAddr : (p.slotSchedule hp).address j with
    | inl i =>
      have hi := Schedule.data_index_le hAddr hj'
      rw [p.oldSymbol_left hp w ⟨j,hj⟩ hAddr]
      have hs : s.address j = Sum.inl i := hab.symm.trans hAddr
      simp [readActual,Run.labels,compiledWord,hs,w,actualCellLift_used a n ⟨i, Nat.lt_succ_of_le hi⟩]
    | inr k =>
      obtain ⟨e,he,hval⟩ := p.oldSymbol_right hp w ⟨j,hj⟩ hAddr
      have hs : s.address j = Sum.inr k := hab.symm.trans hAddr
      have hr := p.match_reorder hp hm hj' hAddr (fun i hi => orderedView_cellKey a hi.le)
      rw [he]
      simp only [readActual,Run.labels,compiledWord,hs,Sum.map_inr,Sum.elim_inr,hval]
      exact congrArg (Run.palette r) hr
  · rw [MarkedSuffix.bankReadIndex,dite_eq_right hj]
    let l := j-(d+1)
    change readActual hp b r a (Sum.inr (key,l)) = _
    have hback : d+1+l = j := by omega
    by_cases hL : l < b.tailLength
    · have hPast : (r.val n).past = p.consumed n := (Program.match_consumed hm le_rfl).symm
      have hWidth : (r.val n).width = Fintype.card (Key n)*b.tailLength := by rw [hB]; rfl
      let k := p.consumed n+l
      have hl : s.gapCount n ≤ k := by rw [Run.gapCount_past,hPast]; exact Nat.le_add_right _ _
      have hlt : l < Fintype.card (Key n)*b.tailLength :=
        hL.trans_le (Nat.le_mul_of_pos_left _ (key_card_pos n))
      have hr : k < s.gapCount (n+1) := by
        rw [Run.gapCount_past,Run.next_past,RunState.size,hPast,hWidth]
        change p.consumed n+l < _
        omega
      have hjk : j = k+n+1 := by
        have : d = n+p.consumed n := rfl
        change j = p.consumed n+l+n+1
        omega
      have hs : s.address j = Sum.inr k := hjk ▸ Schedule.palette_slot_between hl hr
      have hblk : s.blockNumber k = n := Schedule.blockNumber_eq hl hr
      have hRe : reorder s (Run.policy r) a.val k =
          p.consumed n + (bankLabel n b.tailLength (key,⟨l,hL⟩)).val := by
        rw [Run.reorder_eq_read]
        change (r.val (s.blockNumber k)).past + (r.val (s.blockNumber k)).policyVal
          (cellKey a.val (s.blockNumber k)) (k-(r.val (s.blockNumber k)).past) = _
        rw [hblk,hB,← heKey]
        simp only [Bank.past_toState, k, Nat.add_sub_cancel_left]
        change p.consumed n + (if h : l < Fintype.card (Key n)*b.tailLength then
          (putBankFirst n b.tailLength key ⟨l,h⟩).val else 0) = _
        rw [dite_eq_left hlt]
        exact congrArg (p.consumed n + ·) (congrArg Fin.val (putBankFirst_first key ⟨l,hL⟩))
      simp [readActual,hL,compiledWord,hs,Run.labels,hRe]
    · change (if h : l < b.tailLength then _ else (Run.assembly r a.val).val (d+1+l)) = _
      simp [hL,hback,Run.assembly,markedAssembly,Function.comp_def,s]

end Bank

def stemBox {L : ℕ} (w : Fin L → Bool) : Set Cantor := {x | ∀ k : Fin L, x k.val = w k}

theorem stemBox_isOpen {L : ℕ} (w : Fin L → Bool) : IsOpen (stemBox w) := by
  rw [show stemBox w = ⋂ k : Fin L, (fun x : Cantor => x k.val) ⁻¹' {w k} by
    ext x; simp [stemBox]]
  exact isOpen_iInter_of_finite fun k => (isOpen_discrete _).preimage (continuous_apply _)

theorem stemBox_nonempty {L : ℕ} (w : Fin L → Bool) : (stemBox w).Nonempty := by
  let x : Cantor := fun i => if h : i < L then w ⟨i,h⟩ else false
  exact ⟨x,fun k => by simp only [x,dite_eq_left k.isLt]⟩

abbrev ClopenPlan (J : ℕ) := Fin (J+1) → Set Cantor

def previousLen {n : ℕ} (p : Program n) : ℕ :=
  if h : 0 < n then (p ⟨n-1,by omega⟩).len else 0

theorem Program.last_size {n : ℕ} (p : Program n) (hp : p.Valid) (h : 0 < n) :
    (p ⟨n-1,by omega⟩).size = p.consumed n := by
  cases n with
  | zero => omega
  | succ n => simpa [Fin.last] using (p.consumed_eq_size hp).symm

def historyBox {n J : ℕ} (p : Program n) (hp : p.Valid) (Q : ClopenPlan J)
    (z : Cell n ⊕ Fin (p.consumed n)) : Set Cantor :=
  if hn : 0 < n then
    let t := p ⟨n-1,by omega⟩
    match z with
    | Sum.inl u => stemBox (t.stems (Sum.inl (RunState.extendCell (Nat.sub_le n 1) u)))
    | Sum.inr u => stemBox (t.stems (Sum.inr (Fin.cast (p.last_size hp hn).symm u)))
  else Q 0

theorem historyBox_prop {n J : ℕ} (p : Program n) (hp : p.Valid) (Q : ClopenPlan J)
    (hQ : ∀ i, IsOpen (Q i) ∧ (Q i).Nonempty) (z : Cell n ⊕ Fin (p.consumed n)) :
    IsOpen (historyBox p hp Q z) ∧ (historyBox p hp Q z).Nonempty := by
  unfold historyBox
  split
  · cases z <;> exact ⟨stemBox_isOpen _,stemBox_nonempty _⟩
  · exact hQ 0

def zoneSet (n p J : ℕ) : Set (BankVars n p) :=
  range (Sum.inl : (Cell n ⊕ Fin p) → BankVars n p) ∪
    range (fun u : Key n × Fin J => (Sum.inr (u.1,u.2.val) : BankVars n p))

def zoneValue {n J : ℕ} (p : Program n) (hp : p.Valid) (Q : ClopenPlan J)
    (z : BankVars n (p.consumed n)) : Set Cantor :=
  match z with
  | Sum.inl z => historyBox p hp Q z
  | Sum.inr (_,j) => if h : n = 0 ∧ j < J then Q ⟨j+1,by omega⟩ else univ

def stageZone {n J : ℕ} (p : Program n) (hp : p.Valid) (Q : ClopenPlan J) :
    Set (BankVars n (p.consumed n) → Cantor) :=
  (zoneSet n (p.consumed n) J).pi (zoneValue p hp Q)

theorem zoneValue_prop {n J : ℕ} (p : Program n) (hp : p.Valid) (Q : ClopenPlan J)
    (hQ : ∀ i, IsOpen (Q i) ∧ (Q i).Nonempty) (z : BankVars n (p.consumed n)) :
    IsOpen (zoneValue p hp Q z) ∧ (zoneValue p hp Q z).Nonempty := by
  cases z with
  | inl z => exact historyBox_prop p hp Q hQ z
  | inr u =>
    rcases u with ⟨A,j⟩
    have hs : zoneValue p hp Q (Sum.inr (A,j)) =
        (if h : n = 0 ∧ j < J then Q ⟨j+1,by omega⟩ else univ) := rfl
    rw [hs]
    by_cases h : n = 0 ∧ j < J
    · rw [dite_eq_left h]
      exact hQ _
    · rw [dite_eq_right h]
      exact ⟨isOpen_univ,univ_nonempty⟩

theorem stageZone_open {n J : ℕ} (p : Program n) (hp : p.Valid) (Q : ClopenPlan J)
    (hQ : ∀ i, IsOpen (Q i) ∧ (Q i).Nonempty) : IsOpen (stageZone p hp Q) :=
  isOpen_set_pi ((finite_range _).union (finite_range _)) (fun z _ => (zoneValue_prop p hp Q hQ z).1)

theorem stageZone_nonempty {n J : ℕ} (p : Program n) (hp : p.Valid) (Q : ClopenPlan J)
    (hQ : ∀ i, IsOpen (Q i) ∧ (Q i).Nonempty) : (stageZone p hp Q).Nonempty :=
  ⟨fun z => (zoneValue_prop p hp Q hQ z).2.some,fun z _ => (zoneValue_prop p hp Q hQ z).2.some_mem⟩

theorem zone_old {n J : ℕ} {p : Program n} {hp : p.Valid} {Q : ClopenPlan J}
    {x : BankVars n (p.consumed n) → Cantor} (hx : x ∈ stageZone p hp Q) (z : Cell n ⊕ Fin (p.consumed n)) :
    x (Sum.inl z) ∈ historyBox p hp Q z := hx _ (Or.inl (mem_range_self _))

theorem zone_root_fresh {J : ℕ} {p : Program 0} {hp : p.Valid} {Q : ClopenPlan J}
    {x : BankVars 0 (p.consumed 0) → Cantor} (hx : x ∈ stageZone p hp Q)
    (A : Key 0) {j : ℕ} (hj : j < J) : x (Sum.inr (A,j)) ∈ Q ⟨j+1,by omega⟩ := by
  have H : x (Sum.inr (A,j)) ∈ zoneValue p hp Q (Sum.inr (A,j)) :=
    hx _ (Or.inr ⟨(A,⟨j,hj⟩),rfl⟩)
  have hh : (0 : ℕ) = 0 ∧ j < J := ⟨rfl,hj⟩
  change x (Sum.inr (A,j)) ∈ (if h : (0 : ℕ) = 0 ∧ j < J then Q ⟨j+1,by omega⟩ else univ) at H
  rw [dite_eq_left hh] at H
  exact H

theorem bank_extends {n J : ℕ} (p : Program (n+1)) (hp : p.Valid) (Q : ClopenPlan J)
    (b : Bank (n+1) (p.consumed (n+1))) (hl : previousLen p ≤ b.stemLength)
    {x : BankVars (n+1) (p.consumed (n+1)) → Cantor}
    (hx : x ∈ stageZone p hp Q) (hxB : b.agrees x) :
    (p (Fin.last n)).Next b.toState := by
  let t := p (Fin.last n)
  have hP : p.consumed (n+1) = t.size := p.consumed_eq_size hp
  have hL : t.len ≤ b.stemLength := by
    unfold previousLen at hl
    rw [dite_eq_left (Nat.succ_pos n)] at hl
    have he : (⟨n+1-1,by omega⟩ : Fin (n+1)) = Fin.last n := Fin.ext (by
      change n+1-1 = n
      omega)
    rw [he] at hl
    exact hl
  refine ⟨hP,hL,?_⟩
  let prevSize : t.size ≤ b.toState.size := by
    change t.size ≤ p.consumed (n+1)+_
    omega
  refine ⟨prevSize,?_ ,?_⟩
  · intro u k
    let q : Cell (n+1) ⊕ Fin (p.consumed (n+1)) := Sum.inl u
    have h := zone_old hx q
    have hq : x (Sum.inl q) k.val = t.stems (Sum.inl (RunState.cellParent u)) k := by
      unfold historyBox at h
      rw [dite_eq_left (Nat.succ_pos n)] at h
      exact h ⟨k.val,k.isLt⟩
    have he := hxB (Sum.inl u) (Fin.castLE hL k)
    exact he.symm.trans (by simpa only [q,stageEmbedding_cell,Fin.val_castLE] using hq)
  · intro u k
    let e : Fin (p.consumed (n+1)) := Fin.cast hP.symm u
    have h := zone_old hx (Sum.inr e)
    have hh : x (Sum.inl (Sum.inr e)) k.val = t.stems (Sum.inr u) k := by
      unfold historyBox at h
      rw [dite_eq_left (Nat.succ_pos n)] at h
      exact h ⟨k.val,k.isLt⟩
    have he := hxB (Sum.inr (Fin.castAdd _ e)) (Fin.castLE hL k)
    have hf : Fin.castLE prevSize u =
      (Fin.castAdd (Fintype.card (Key (n+1))*b.tailLength) e : Fin b.toState.size) := Fin.ext rfl
    rw [hf]
    exact he.symm.trans (by simpa only [stageEmbedding_old,Fin.val_castLE] using hh)

theorem bank_push_valid {n J : ℕ} (p : Program n) (hp : p.Valid) (Q : ClopenPlan J)
    (b : Bank n (p.consumed n)) (hM : 0 < b.tailLength)
    (hAge : n < b.stemLength) (hInj : Injective b.stems) (hl : previousLen p ≤ b.stemLength)
    {x : BankVars n (p.consumed n) → Cantor} (hx : x ∈ stageZone p hp Q) (hxB : b.agrees x) :
    (p.push b.toState).Valid := by
  apply p.valid_push hp b.toState (b.toState_sound hM hAge hInj)
  · intro hn
    subst n
    exact p.consumed_zero
  · intro i hi
    subst n
    exact bank_extends p hp Q b hl hx hxB

namespace Program

def empty : Program 0 := fun i => Fin.elim0 i

theorem empty_valid : empty.Valid := by
  refine ⟨fun h => False.elim ((Nat.not_lt_zero _) h),(fun i => (Fin.elim0 i : False).elim),fun i h => ?_⟩
  omega

end Program

structure SeekData (J : ℕ) where
  plan : ClopenPlan J
  planProp : ∀ i, IsOpen (plan i) ∧ (plan i).Nonempty
  tests : ℕ → Set (ℕ → Cantor)
  testProp : ∀ n, IsOpen (tests n) ∧ Dense (tests n)

structure SeekStep {J n : ℕ} (D : SeekData J) (p : Program n) (hp : p.Valid) where
  bank : Bank n (p.consumed n)
  valid : (p.push bank.toState).Valid
  cert : ∀ x, bank.agrees x → x ∈ stageZone p hp D.plan ∧
    ∀ w : OrderedCells n, MarkedSuffix.bankRead (p.oldEmbedding hp w) (cellKey (orderedRow w) n) x ∈ D.tests n

noncomputable def SeekData.nextStep {J n : ℕ} (D : SeekData J) (p : Program n) (hp : p.Valid) :
    SeekStep D p hp := by
  let Zone := stageZone p hp D.plan
  let hB := exists_bank p hp J (previousLen p) (D.tests n) (D.testProp n).1 (D.testProp n).2
    Zone (stageZone_open p hp D.plan D.planProp) (stageZone_nonempty p hp D.plan D.planProp)
  let b := hB.choose
  have H := hB.choose_spec
  obtain ⟨hM,hL,hAge,hI,nonempty,hTest⟩ := H
  have Hvalid : (p.push b.toState).Valid := by
    obtain ⟨x,hx⟩ := nonempty
    exact bank_push_valid p hp D.plan b ((Nat.zero_le J).trans_lt hM) hAge hI hL (hTest x hx).1 hx
  exact ⟨b,Hvalid,hTest⟩

noncomputable def SeekData.prefix {J : ℕ} (D : SeekData J) : (n : ℕ) → {p : Program n // p.Valid}
  | 0 => ⟨Program.empty,Program.empty_valid⟩
  | n+1 =>
    let cur := D.prefix n
    let t := D.nextStep cur.val cur.property
    ⟨cur.val.push t.bank.toState,t.valid⟩

noncomputable def SeekData.rawRun {J : ℕ} (D : SeekData J) (n : ℕ) : RunState n :=
  let cur := D.prefix n
  (D.nextStep cur.val cur.property).bank.toState

theorem SeekData.prefix_eq {J : ℕ} (D : SeekData J) :
    ∀ (n : ℕ) (i : Fin n), D.rawRun i.val = (D.prefix n).val i := by
  intro n
  induction n with
  | zero => exact fun i => (Fin.elim0 i : False).elim
  | succ n ih =>
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change D.rawRun n = Program.push (D.prefix n).val (D.rawRun n) (Fin.last n)
      rw [Program.push_last]
    · change D.rawRun j.val = Program.push (D.prefix n).val (D.rawRun n) j.castSucc
      rw [Program.push_old]
      exact ih j

noncomputable def SeekData.run {J : ℕ} (D : SeekData J) : Run := by
  refine ⟨D.rawRun,?_⟩
  change (D.rawRun 0).past = 0 ∧ (∀ i, (D.rawRun i).Sound) ∧
    ∀ i, (D.rawRun i).Next (D.rawRun (i+1))
  refine ⟨?_ ,fun i => ?_,fun i => ?_⟩
  · rw [D.prefix_eq 1 ⟨0,by omega⟩]
    exact (D.prefix 1).property.1 (by omega)
  · rw [D.prefix_eq (i+1) ⟨i,by omega⟩]
    exact (D.prefix (i+1)).property.2.1 ⟨i,by omega⟩
  · rw [D.prefix_eq (i+2) ⟨i,by omega⟩,D.prefix_eq (i+2) ⟨i+1,by omega⟩]
    exact (D.prefix (i+2)).property.2.2 i (by omega)

theorem SeekData.output_tests {J : ℕ} (D : SeekData J) (a : fixedCarrier) :
    (∀ j : Fin (J+1), (Run.assembly D.run a.val).val j.val ∈ D.plan j) ∧
      ∀ n, (Run.assembly D.run a.val).val ∈ D.tests n := by
  have runStage (n : ℕ) :
      let p := D.prefix n
      let b := (D.nextStep p.val p.property).bank
      let y := Bank.readActual p.property b D.run a
      let w := orderedView a n
      let k := cellKey (orderedRow w) n
      y ∈ stageZone p.val p.property D.plan ∧
        (Run.assembly D.run a.val).val ∈ D.tests n ∧
        MarkedSuffix.bankRead (p.val.oldEmbedding p.property w) k y =
          (Run.assembly D.run a.val).val := by
    let p := D.prefix n
    let b := (D.nextStep p.val p.property).bank
    let y := Bank.readActual p.property b D.run a
    have hm : p.val.Matches D.run := D.prefix_eq n
    have hB : D.run.val n = b.toState := rfl
    have hy := b.readActual_agrees p.property D.run a hB
    obtain ⟨hzone,hG⟩ := (D.nextStep p.val p.property).cert y hy
    have he := b.readActual_assembly p.property D.run hm hB a
    exact ⟨hzone,he ▸ hG (orderedView a n),he⟩
  refine ⟨fun j => ?_,fun n => (runStage n).2.1⟩
  let p := D.prefix 0
  let b := (D.nextStep p.val p.property).bank
  let y := Bank.readActual p.property b D.run a
  let w := orderedView a 0
  let A := cellKey (orderedRow w) 0
  have hlocal := runStage 0
  have hZ : y ∈ stageZone p.val p.property D.plan := hlocal.1
  have hRead : MarkedSuffix.bankRead (p.val.oldEmbedding p.property w) A y =
    (Run.assembly D.run a.val).val := hlocal.2.2
  rw [← hRead]
  have hlen : (p.val.slotSchedule p.property).slot 0 + 1 = 1 := by
    rw [(p.val.slotSchedule p.property).zero]
  change y (MarkedSuffix.bankReadIndex (p.val.oldEmbedding p.property w) A j.val) ∈ D.plan j
  by_cases hj : j.val = 0
  · have hlt : j.val < (p.val.slotSchedule p.property).slot 0 + 1 := by rw [hlen,hj]; omega
    have hroot := zone_old hZ (p.val.oldEmbedding p.property w ⟨j.val,hlt⟩)
    have hEq : j = 0 := Fin.ext hj
    rw [MarkedSuffix.bankReadIndex,dite_eq_left hlt,show D.plan j = D.plan 0 from congrArg D.plan hEq]
    simpa only [historyBox,dite_eq_right (Nat.not_lt_zero _)] using hroot
  · have hlt : ¬ j.val < (p.val.slotSchedule p.property).slot 0 + 1 := by rw [hlen]; omega
    have hjJ : j.val-1 < J := by have := j.isLt; omega
    have hroot := zone_root_fresh hZ A hjJ
    have he : (⟨j.val-1+1,by omega⟩ : Fin (J+1)) = j := Fin.ext (by
      change j.val-1+1 = j.val
      omega)
    rw [MarkedSuffix.bankReadIndex,dite_eq_right hlt,hlen]
    simpa only [he] using hroot

theorem exists_run_steering {J : ℕ} (D : SeekData J) :
    ∃ r : Run, ∀ a : fixedCarrier,
      (∀ j : Fin (J+1), (Run.assembly r a.val).val j.val ∈ D.plan j) ∧
        ∀ n, (Run.assembly r a.val).val ∈ D.tests n :=
  ⟨D.run,D.output_tests⟩

abbrev RawRow := ℕ → Cantor

def planted {J : ℕ} (Q : ClopenPlan J) : Set RawRow := {x | ∀ i : Fin (J+1), x i.val ∈ Q i}

theorem exists_clopen_plan {O : Set RawRow} (ho : IsOpen O) {x : RawRow} (hx : x ∈ O) :
    ∃ J, ∃ Q : ClopenPlan J,
      (∀ i, IsClopen (Q i) ∧ (Q i).Nonempty) ∧ x ∈ planted Q ∧ planted Q ⊆ O := by
  classical
  obtain ⟨F,V,hV,hsub⟩ := isOpen_pi_iff.mp ho x hx
  let J := F.sup id
  have hloc (i) (hi : i ∈ F) := JPCube.exists_prefix (hV i hi).1 (hV i hi).2 0
  let m : ℕ → ℕ := fun i => if h : i ∈ F then (hloc i h).choose else 0
  let Q : ClopenPlan J := fun i => PiNat.cylinder (x i.val) (m i.val)
  have hc (i : Fin (J+1)) : IsClopen (Q i) := by
    refine ⟨?_,PiNat.isOpen_cylinder _ _ _⟩
    rw [show Q i = ⋂ k : Fin (m i.val), (fun u : Cantor => u k.val) ⁻¹' {x i.val k.val} by
      ext u
      constructor
      · intro hu
        exact mem_iInter.mpr fun k => PiNat.mem_cylinder_iff.mp hu k.val k.isLt
      · intro hu
        exact PiNat.mem_cylinder_iff.mpr (fun k hk => mem_iInter.mp hu ⟨k,hk⟩)]
    exact isClosed_iInter fun k => isClosed_singleton.preimage (continuous_apply _)
  refine ⟨J,Q,fun i => ⟨hc i,⟨_,PiNat.self_mem_cylinder _ _⟩⟩,
    (fun i => PiNat.self_mem_cylinder _ _),fun y hy => hsub ?_⟩
  intro i hi
  have hi' : i ∈ F := hi
  have hJ : i ≤ J := Finset.le_sup (f := id) hi'
  have hC := hy (⟨i,Nat.lt_succ_of_le hJ⟩ : Fin (J+1))
  have hm : m i = (hloc i hi').choose := dite_eq_left hi'
  exact (hloc i hi').choose_spec.2 (hm ▸ hC)

theorem planted_clopen {J : ℕ} {Q : ClopenPlan J} (hQ : ∀ i, IsClopen (Q i)) :
    IsClopen (planted Q) := by
  rw [show planted Q = ⋂ i : Fin (J+1), (fun x : RawRow => x i.val) ⁻¹' Q i by
    ext x
    simp [planted]]
  exact ⟨isClosed_iInter (fun i => (hQ i).1.preimage (continuous_apply _)),
    isOpen_iInter_of_finite (fun i => (hQ i).2.preimage (continuous_apply _))⟩

theorem exists_run_cofinal {V : Set Row} (hV : IsOpen V) (hVne : V.Nonempty)
    (D : Set V) (hD : D ∈ residual V) :
    ∃ r : Run, ∀ a : fixedCarrier, ∃ ha : Run.assembly r a.val ∈ V,
      (⟨Run.assembly r a.val,ha⟩ : V) ∈ D := by
  classical
  let _ : BaireSpace Row := isGδ_injective_row.baireSpace_of_dense MarkedSuffix.dense_injective_array
  let _ : BaireSpace V := hV.baireSpace
  let e (x : V) : RawRow := x.val.val
  have he : Continuous e := continuous_subtype_val.comp continuous_subtype_val
  obtain ⟨O,hO,hOV⟩ := isOpen_induced_iff.mp hV
  obtain ⟨x,hx⟩ := hVne
  have hxO : x.val ∈ O := by rw [← hOV] at hx; exact hx
  obtain ⟨J,Q,hQ,hxC,hCO⟩ := exists_clopen_plan hO hxO
  let C := planted Q
  have hC : IsClopen C := planted_clopen (fun i => (hQ i).1)
  obtain ⟨D₀,hD₀,hg,hd⟩ := (mem_residual (X := V)).mp hD
  obtain ⟨H,hH,hDH⟩ := hg.eq_iInter_nat
  have hHD (n) : Dense (H n) := hd.mono (by rw [hDH]; exact iInter_subset _ _)
  have ho (n) : ∃ B : Set RawRow, IsOpen B ∧ e ⁻¹' B = H n := by
    obtain ⟨A,hA,heA⟩ := isOpen_induced_iff.mp (hH n)
    obtain ⟨B,hB,heB⟩ := isOpen_induced_iff.mp hA
    exact ⟨B,hB,show Subtype.val ⁻¹' (Subtype.val ⁻¹' B) = H n by rw [heB,heA]⟩
  let G (n : ℕ) : Set RawRow := (ho n).choose ∪ Cᶜ
  have hGopen (n) : IsOpen (G n) := (ho n).choose_spec.1.union hC.1.isOpen_compl
  have hGdense (n) : Dense (G n) := by
    refine dense_iff_inter_open.mpr fun U hU hUne => ?_
    by_cases Hn : (U ∩ Cᶜ).Nonempty
    · obtain ⟨y,hyU,hyC⟩ := Hn
      exact ⟨y,hyU,Or.inr hyC⟩
    · have hUC : U ⊆ C := fun y hy => by
        by_contra hn
        exact Hn ⟨y,hy,hn⟩
      obtain ⟨a,ha,haU⟩ := MarkedSuffix.dense_injective_array.exists_mem_open hU hUne
      let y : Row := ⟨a,ha⟩
      have hy : y ∈ V := hOV ▸ hCO (hUC haU)
      have hne : (e ⁻¹' U).Nonempty := ⟨⟨y,hy⟩,haU⟩
      obtain ⟨z,hzn,hzU⟩ := (hHD n).exists_mem_open (hU.preimage he) hne
      have hz : z ∈ e ⁻¹' (ho n).choose := by rw [(ho n).choose_spec.2]; exact hzn
      exact ⟨e z,hzU,Or.inl hz⟩
  let T : SeekData J := ⟨Q,fun i => ⟨(hQ i).1.2,(hQ i).2⟩,G,fun n => ⟨hGopen n,hGdense n⟩⟩
  obtain ⟨r,hr⟩ := exists_run_steering T
  refine ⟨r,fun a => ?_⟩
  let y := Run.assembly r a.val
  have hyC : y.val ∈ C := (hr a).1
  have hyV : y ∈ V := hOV ▸ hCO hyC
  refine ⟨hyV,hD₀ ?_⟩
  rw [hDH]
  apply mem_iInter.mpr
  intro n
  have hyGn : y.val ∈ G n := (hr a).2 n
  have hyH : y.val ∈ (ho n).choose := hyGn.resolve_right (fun h => h hyC)
  exact (ho n).choose_spec.2 ▸ (show (⟨y,hyV⟩ : V) ∈ e ⁻¹' (ho n).choose from hyH)

end InvariantsUniversality.MarkedCompact
