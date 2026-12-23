module

public import MarkedRun

@[expose] public section

open Set Function Filter Topology TopologicalSpace
open scoped Topology

namespace InvariantsUniversality.MarkedCompact
open JPCube MarkedRoster

namespace RunState

def extendCell {i j : ℕ} (h : i ≤ j) (u : Cell j) : Cell i :=
  fun k => u (Fin.castLE (Nat.add_le_add_right h 2) k)

def paddedCell {n : ℕ} (u : Cell n) : Cantor :=
  fun k => if hk : k < n+2 then u ⟨k,hk⟩ else false

@[simp] theorem cell_padded {n : ℕ} (u : Cell n) : cell n (paddedCell u) = u :=
  funext fun k => by simp [cell,paddedCell,k.isLt]

end RunState

abbrev Program (n : ℕ) := (i : Fin n) → RunState i.val

namespace Program

def push {n : ℕ} (p : Program n) (t : RunState n) : Program (n+1) :=
  Fin.snoc (α := fun i => RunState i.val) p t

@[simp] theorem push_old {n : ℕ} (p : Program n) (t : RunState n) (i : Fin n) :
    push p t i.castSucc = p i := Fin.snoc_castSucc _ _ _

@[simp] theorem push_last {n : ℕ} (p : Program n) (t : RunState n) :
    push p t (Fin.last n) = t := Fin.snoc_last _ _

def Valid {n : ℕ} (p : Program n) : Prop :=
  (∀ h : 0 < n, (p ⟨0,h⟩).past = 0) ∧ (∀ i, (p i).Sound) ∧
    ∀ (i : ℕ) (h : i+1 < n), (p ⟨i,by omega⟩).Next (p ⟨i+1,h⟩)

def room {n : ℕ} (p : Program n) (i : ℕ) : ℕ :=
  if hi : i < n then (p ⟨i,hi⟩).width else 1

theorem room_pos {n : ℕ} (p : Program n) (hp : p.Valid) (i : ℕ) :
    0 < p.room i := by
  by_cases hi : i < n
  · simpa [room,hi] using (hp.2.1 ⟨i,hi⟩).1
  · simp [room,hi]

def consumed {n : ℕ} (p : Program n) (i : ℕ) : ℕ :=
  ∑ j ∈ Finset.range i, p.room j

@[simp] theorem consumed_zero {n : ℕ} (p : Program n) : p.consumed 0 = 0 := by simp [consumed]

theorem consumed_succ {n : ℕ} (p : Program n) (i : ℕ) :
    p.consumed (i+1) = p.consumed i + p.room i :=
  Finset.sum_range_succ _ _

theorem consumed_eq_past {n : ℕ} (p : Program n) (hp : p.Valid) {i : ℕ} (hi : i < n) :
    p.consumed i = (p ⟨i,hi⟩).past := by
  induction i with
  | zero => simpa using (hp.1 hi).symm
  | succ i ih =>
    rw [consumed_succ,ih (by omega)]
    have he := (hp.2.2 i hi).1
    unfold RunState.size at he
    rw [he]
    have hilt : i < n := by omega
    simp [room,hilt]

theorem consumed_eq_size {n : ℕ} (p : Program (n+1)) (hp : p.Valid) :
    p.consumed (n+1) = (p (Fin.last n)).size := by
  rw [consumed_succ,consumed_eq_past p hp (Nat.lt_succ_self n)]
  simp [RunState.size,room,Fin.last]

@[simp] theorem room_push_old {n : ℕ} (p : Program n) (t : RunState n) {i : ℕ} (hi : i < n) :
    (p.push t).room i = p.room i := by
  have hl : i < n+1 := by omega
  simp only [room,dite_eq_left hi,dite_eq_left hl]
  exact congrArg RunState.width (push_old p t ⟨i,hi⟩)

theorem consumed_push {n : ℕ} (p : Program n) (t : RunState n) {i : ℕ} (hi : i ≤ n) :
    (p.push t).consumed i = p.consumed i := by
  apply Finset.sum_congr rfl
  intro j hj
  exact room_push_old p t ((Finset.mem_range.mp hj).trans_le hi)

theorem valid_push {n : ℕ} (p : Program n) (hp : p.Valid) (t : RunState n)
    (hs : t.Sound) (hz : n = 0 → t.past = 0)
    (ht : ∀ i (hi : n = i+1), (p ⟨i,by omega⟩).Next (hi ▸ t)) :
    (p.push t).Valid := by
  refine ⟨fun h => ?_,fun i => ?_,fun i hi => ?_⟩
  · by_cases hn : 0 < n
    · change (p.push t (Fin.castSucc ⟨0,hn⟩)).past = 0
      rw [push_old]
      exact hp.1 hn
    · have hzero : n = 0 := by omega
      subst n
      have he : (⟨0,h⟩ : Fin 1) = Fin.last 0 := Fin.ext rfl
      change (p.push t ⟨0,h⟩).past = 0
      rw [he,push_last]
      exact hz rfl
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa using hs
    · simpa using hp.2.1 j
  · by_cases hlt : i+1 < n
    · change (p.push t (Fin.castSucc ⟨i,by omega⟩)).Next
        (p.push t (Fin.castSucc ⟨i+1,hlt⟩))
      rw [push_old, push_old]
      exact hp.2.2 i hlt
    · have hEq : i+1 = n := by omega
      subst n
      change (p.push t (Fin.castSucc ⟨i,by omega⟩)).Next (p.push t (Fin.last (i+1)))
      rw [push_old,push_last]
      exact ht i rfl

def slotSchedule {n : ℕ} (p : Program n) (hp : p.Valid) : Schedule where
  slot := fun i => i+p.consumed i
  zero := by simp
  gap := fun i => by
    have hpos := p.room_pos hp i
    change i+p.consumed i + 2 ≤ i+1+p.consumed (i+1)
    rw [consumed_succ]
    omega

theorem slotGap_eq {n : ℕ} (p : Program n) (hp : p.Valid) (i : ℕ) :
    (slotSchedule p hp).gapCount i = p.consumed i := by
  simp [Schedule.gapCount,slotSchedule]

theorem slotWidth_eq {n : ℕ} (p : Program n) (hp : p.Valid) (i : ℕ) :
    (slotSchedule p hp).width i = p.room i := by
  simp [Schedule.width,slotGap_eq,consumed_succ]

def basePolicy {n : ℕ} (p : Program n) (i : ℕ) (A : Key i) : Equiv.Perm (Fin (p.room i)) :=
  if hi : i < n then cast (congrArg (fun k => Equiv.Perm (Fin k)) (by simp [room,hi]))
    ((p ⟨i,hi⟩).policy A)
  else Equiv.refl _

def packedPolicy {n : ℕ} (p : Program n) (hp : p.Valid) : Policy (slotSchedule p hp) :=
  fun i A =>
    { toFun := fun j => Fin.cast (slotWidth_eq p hp i).symm (basePolicy p i A (Fin.cast (slotWidth_eq p hp i) j))
      invFun := fun j => Fin.cast (slotWidth_eq p hp i).symm ((basePolicy p i A).symm
        (Fin.cast (slotWidth_eq p hp i) j))
      left_inv := by intro j; simp
      right_inv := by intro j; simp }
end Program

noncomputable instance keyFintype (n : ℕ) : Fintype (Key n) := Fintype.ofFinite _

theorem key_card_pos (n : ℕ) : 0 < Fintype.card (Key n) := Fintype.card_pos

noncomputable def bankLabel (n M : ℕ) : Key n × Fin M ≃ Fin (Fintype.card (Key n)*M) :=
  (Equiv.prodCongr (Fintype.equivFin (Key n)) (Equiv.refl _)).trans finProdFinEquiv

noncomputable def putBankFirst (n M : ℕ) (A : Key n) : Equiv.Perm (Fin (Fintype.card (Key n)*M)) :=
  finProdFinEquiv.symm.trans
    ((Equiv.prodCongr (Equiv.swap (⟨0,key_card_pos n⟩ : Fin (Fintype.card (Key n)))
      (Fintype.equivFin (Key n) A)) (Equiv.refl _)).trans finProdFinEquiv)

theorem putBankFirst_first {n M : ℕ} (A : Key n) (j : Fin M) :
    putBankFirst n M A ⟨j.val,j.isLt.trans_le
      (Nat.le_mul_of_pos_left M (key_card_pos n))⟩ = bankLabel n M (A,j) := by
  have h0 : finProdFinEquiv (⟨0,key_card_pos n⟩,j) =
      (⟨j.val,j.isLt.trans_le (Nat.le_mul_of_pos_left M (key_card_pos n))⟩ :
        Fin (Fintype.card (Key n)*M)) := Fin.ext (by rfl)
  rw [← h0]
  simp [putBankFirst,bankLabel,Equiv.prodCongr_apply]

namespace Schedule

theorem anchor_eq_of_agree_through {s t : Schedule} {j n : ℕ}
    (h : ∀ i ≤ n, s.slot i = t.slot i) (hj : j ≤ s.slot n) :
    s.anchor j = t.anchor j := by
  let i := s.anchor j
  have hi : i ≤ n := s.anchor_min hj
  exact (t.anchor_eq (by rw [← h _ hi]; exact s.anchor_spec j)
    (fun k hk => by rw [← h _ (hk.le.trans hi)]; exact s.le_before_anchor hk)).symm

theorem address_eq_of_agree_through {s t : Schedule} {j n : ℕ}
    (h : ∀ i ≤ n, s.slot i = t.slot i) (hj : j ≤ s.slot n) :
    s.address j = t.address j := by
  have he := anchor_eq_of_agree_through h hj
  simp [address,← he,← h _ (s.anchor_min hj)]

theorem data_index_le {s : Schedule} {j i n : ℕ}
    (h : s.address j = Sum.inl i) (hj : j ≤ s.slot n) : i ≤ n := by
  rw [← address_anchor_eq_of_data h]
  exact s.anchor_min hj

theorem palette_block_lt {s : Schedule} {j k n : ℕ}
    (h : s.address j = Sum.inr k) (hj : j ≤ s.slot n) : s.blockNumber k < n := by
  have h1 := s.blockNumber_succ k
  have h2 := palette_index_anchor h
  have h3 := s.anchor_min hj
  omega

theorem palette_slot_between {s : Schedule} {i k : ℕ}
    (hl : s.gapCount i ≤ k) (hr : k < s.gapCount (i+1)) :
    s.address (k+i+1) = Sum.inr k := by
  have he := blockNumber_eq hl hr
  have he' : s.gapIndex k = i+1 := by rw [← s.blockNumber_succ,he]
  rw [Nat.add_assoc,← he',s.address_palette]

end Schedule

abbrev OrderedCells (n : ℕ) := Fin (n+1) ↪ Cell n

instance orderedCellsFinite (n : ℕ) : Finite (OrderedCells n) :=
  Finite.of_injective (fun f => f.toFun) (by intro f g h; exact Function.Embedding.ext_iff.mpr (congrFun h))

def orderedRow {n : ℕ} (w : OrderedCells n) : Row := by
  let f : ℕ → Cantor := fun j => if hj : j < n+1 then RunState.paddedCell (w ⟨j,hj⟩)
    else fun k => decide (k = n+2+j)
  refine ⟨f,fun i j h => ?_⟩
  by_cases hi : i < n+1 <;> by_cases hj : j < n+1
  · have hv : w ⟨i,hi⟩ = w ⟨j,hj⟩ := by
      have hh := congrArg (RunState.cell n) h
      simpa only [f,dite_eq_left hi,dite_eq_left hj,RunState.cell_padded] using hh
    exact congrArg Fin.val (w.injective hv)
  · have he := congrFun h (n+2+j)
    simp only [f,dite_eq_left hi,dite_eq_right hj,RunState.paddedCell,dite_eq_right (show ¬ n+2+j < n+2 by omega),decide_true] at he
    cases he
  · have he := congrFun h (n+2+i)
    simp only [f,dite_eq_right hi,dite_eq_left hj,RunState.paddedCell,dite_eq_right (show ¬ n+2+i < n+2 by omega),decide_true] at he
    cases he
  · have he := congrFun h (n+2+i)
    simp only [f,dite_eq_right hi,dite_eq_right hj,decide_true] at he
    have hn : n+2+i = n+2+j := of_decide_eq_true he.symm
    omega

@[simp] theorem orderedRow_cell {n : ℕ} (w : OrderedCells n) (i : Fin (n+1)) :
    RunState.cell n ((orderedRow w).val i.val) = w i := by
  simp only [orderedRow,dite_eq_left i.isLt,RunState.cell_padded]

theorem cellKey_eq_of_cells {n : ℕ} {a b : Row} {i : ℕ} (hi : i ≤ n)
    (h : ∀ j ≤ n, RunState.cell n (a.val j) = RunState.cell n (b.val j)) :
    cellKey a i = cellKey b i := by
  classical
  have h' (j) (hj : j < i+1) : RunState.cell i (a.val j) = RunState.cell i (b.val j) :=
    congrArg (RunState.extendCell hi) (h j (by omega))
  simp only [cellKey,rosterSet,Finset.image_image]
  apply Finset.image_congr
  intro j hj
  exact h' j (Finset.mem_range.mp hj)

theorem fixed_cells_inj {a : Row} (ha : a ∈ fixedCarrier) (n : ℕ) :
    Injective (fun i : Fin (n+1) => RunState.cell n (a.val i.val)) := by
  intro i j h
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with hlt | he | hgt
  · have H : a.val ∈ fixedRawCarrier := ha
    obtain ⟨k,hk,hne⟩ := H i.val j.val hlt
    exact False.elim (hne (congrFun h (⟨k,by omega⟩ : Fin (n+2))))
  · exact he
  · have H : a.val ∈ fixedRawCarrier := ha
    obtain ⟨k,hk,hne⟩ := H j.val i.val hgt
    exact False.elim (hne (congrFun h.symm (⟨k,by omega⟩ : Fin (n+2))))

noncomputable def orderedView (a : fixedCarrier) (n : ℕ) : OrderedCells n :=
  ⟨_,fixed_cells_inj a.property n⟩

theorem orderedView_cellKey (a : fixedCarrier) {n i : ℕ} (hi : i ≤ n) :
    cellKey (orderedRow (orderedView a n)) i = cellKey a.val i := by
  apply cellKey_eq_of_cells hi
  intro j hj
  have h := orderedRow_cell (orderedView a n) ⟨j,by omega⟩
  exact h

namespace Program

theorem castPerm_val {v w : ℕ} (h : v = w) (F : Equiv.Perm (Fin w)) (u : Fin v) :
    ((cast (congrArg (fun n => Equiv.Perm (Fin n)) h.symm) F) u).val = (F (Fin.cast h u)).val := by
  subst w
  rfl

theorem packed_reorder_read {n : ℕ} (p : Program n) (hp : p.Valid) (a : Row) (k : ℕ)
    (hi : (p.slotSchedule hp).blockNumber k < n) :
    let i := (p.slotSchedule hp).blockNumber k
    let t := p ⟨i,hi⟩
    reorder (p.slotSchedule hp) (p.packedPolicy hp) a k =
      t.past + t.policyVal (cellKey a i) (k-t.past) := by
  let s := p.slotSchedule hp
  let i := s.blockNumber k
  let t := p ⟨i,hi⟩
  have hi' : i < n := hi
  have hroom : p.room i = t.width := by simp only [room,dite_eq_left hi',t]
  have hwidth : s.width i = t.width := (slotWidth_eq p hp i).trans hroom
  have hgap : s.gapCount i = t.past :=
    (slotGap_eq p hp i).trans (consumed_eq_past p hp hi)
  have hoff : (s.blockOffset k).val = k-t.past := by
    change k-s.gapCount i = _
    rw [hgap]
  have hv : k-t.past < t.width := by rw [← hoff,← hwidth]; exact (s.blockOffset k).isLt
  have hb : ∀ (u : Fin (s.width i)), (p.packedPolicy hp i (cellKey a i) u).val =
      (t.policy (cellKey a i) (Fin.cast hwidth u)).val := by
    intro u
    change (basePolicy p i (cellKey a i) (Fin.cast (slotWidth_eq p hp i) u)).val = _
    unfold basePolicy
    rw [dite_eq_left hi']
    exact castPerm_val hroom _ _
  have ho : Fin.cast hwidth (s.blockOffset k) = ⟨k-t.past,hv⟩ := Fin.ext hoff
  change s.gapCount i + (p.packedPolicy hp i (cellKey a i) (s.blockOffset k)).val =
    t.past + t.policyVal (cellKey a i) (k-t.past)
  rw [hgap,hb,ho]
  simp [RunState.policyVal,hv]

noncomputable def oldSymbol {n : ℕ} (p : Program n) (hp : p.Valid)
    (w : OrderedCells n) (j : Fin ((p.slotSchedule hp).slot n + 1)) : Cell n ⊕ Fin (p.consumed n) :=
  match he : (p.slotSchedule hp).address j.val with
  | Sum.inl i => Sum.inl (w ⟨i, Nat.lt_succ_of_le (Schedule.data_index_le he (Nat.le_of_lt_succ j.isLt))⟩)
  | Sum.inr k =>
    Sum.inr ⟨reorder (p.slotSchedule hp) (p.packedPolicy hp) (orderedRow w) k,by
      have h := Schedule.palette_block_lt he (Nat.le_of_lt_succ j.isLt)
      have hlt := (reorder_in_block (p.slotSchedule hp) (p.packedPolicy hp) (orderedRow w) k).2
      have hle := ((p.slotSchedule hp).gapCount_mono.monotone (Nat.succ_le_of_lt h))
      have hlt' := hlt.trans_le hle
      rw [slotGap_eq] at hlt'
      exact hlt'⟩


theorem oldSymbol_left {n : ℕ} (p : Program n) (hp : p.Valid) (w : OrderedCells n)
    (j : Fin ((p.slotSchedule hp).slot n + 1)) {i : ℕ}
    (h : (p.slotSchedule hp).address j.val = Sum.inl i) :
    oldSymbol p hp w j = Sum.inl (w ⟨i,Nat.lt_succ_of_le (Schedule.data_index_le h
      (Nat.le_of_lt_succ j.isLt))⟩) := by
  unfold oldSymbol
  split
  · rename_i j' he
    have hEq := Sum.inl.inj (he.symm.trans h)
    subst i
    rfl
  · rename_i k he
    have hf := he.symm.trans h
    cases hf

theorem oldSymbol_right {n : ℕ} (p : Program n) (hp : p.Valid) (w : OrderedCells n)
    (j : Fin ((p.slotSchedule hp).slot n + 1)) {k : ℕ}
    (h : (p.slotSchedule hp).address j.val = Sum.inr k) :
    ∃ e : Fin (p.consumed n), oldSymbol p hp w j = Sum.inr e ∧
      e.val = reorder (p.slotSchedule hp) (p.packedPolicy hp) (orderedRow w) k := by
  unfold oldSymbol
  split
  · rename_i i he
    have hf := he.symm.trans h
    cases hf
  · rename_i k' he
    have hEq := Sum.inr.inj (he.symm.trans h)
    subst k
    exact ⟨_,rfl,rfl⟩

noncomputable def oldEmbedding {n : ℕ} (p : Program n) (hp : p.Valid) (w : OrderedCells n) :
    Fin ((p.slotSchedule hp).slot n+1) ↪ (Cell n ⊕ Fin (p.consumed n)) where
  toFun := oldSymbol p hp w
  inj' := by
    intro i j h
    apply Fin.ext
    apply (p.slotSchedule hp).addressEquiv.injective
    change (p.slotSchedule hp).address i.val = (p.slotSchedule hp).address j.val
    cases hi : (p.slotSchedule hp).address i.val <;> cases hj : (p.slotSchedule hp).address j.val
    · rw [oldSymbol_left p hp w i hi,oldSymbol_left p hp w j hj] at h
      have hfin := w.injective (Sum.inl.inj h)
      exact congrArg Sum.inl (congrArg Fin.val hfin)
    · obtain ⟨e,he,_⟩ := oldSymbol_right p hp w j hj
      rw [oldSymbol_left p hp w i hi,he] at h
      cases h
    · obtain ⟨e,he,_⟩ := oldSymbol_right p hp w i hi
      rw [he,oldSymbol_left p hp w j hj] at h
      cases h
    · obtain ⟨e,he,hv⟩ := oldSymbol_right p hp w i hi
      obtain ⟨e',he',hv'⟩ := oldSymbol_right p hp w j hj
      rw [he,he'] at h
      have hvv := congrArg Fin.val (Sum.inr.inj h)
      have heq := (reorder_bijective (p.slotSchedule hp) (p.packedPolicy hp) (orderedRow w)).1
        (hv.symm.trans (hvv.trans hv'))
      exact congrArg Sum.inr heq

end Program

end InvariantsUniversality.MarkedCompact
