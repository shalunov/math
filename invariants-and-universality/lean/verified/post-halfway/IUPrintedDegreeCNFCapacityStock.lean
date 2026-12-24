import IUPrintedDegreeCNFSlotsStock

universe u
namespace InvariantsUniversality.Chapter4.Interval
namespace DegreeOrdinal
open Ordinal Order Set Function
open scoped Classical
noncomputable section
set_option maxHeartbeats 3700000

theorem fin_index_le_image {k n : ℕ} (f : Fin k ↪o Fin n) (j : Fin k) :
    j.1≤(f j).1 := by
  have H : ∀ i : ℕ,∀ h : i<k,i≤(f ⟨i,h⟩).1 := by
    intro i
    induction i with
    | zero => exact fun _=>Nat.zero_le _
    | succ i ih =>
      intro h
      have hi : i<k := (Nat.lt_succ_self i).trans h
      have l : (f ⟨i,hi⟩).1<(f ⟨i+1,h⟩).1 := f.strictMono (Nat.lt_succ_self i)
      exact Nat.succ_le_iff.mpr ((ih hi).trans_lt l)
  exact H j.1 j.2

variable {a : Ordinal.{u}} (A : DegreeCNF a) (T : Set (Rank a))
local notation "Es" => A.exponents
local notation "S" => sums Es

def blockHits : Finset (Fin A.exponents.length) :=
  Finset.univ.filter (fun i=>∃ r∈T,start Es i.1≤r.1 ∧ r.1<start Es (i.1+1))

theorem mem_blockHits (i : Fin A.exponents.length) :
    i∈blockHits A T ↔ ∃ r∈T,start Es i.1≤r.1 ∧ r.1<start Es (i.1+1) := by simp [blockHits]

def tailHits : Finset (Fin A.tail) := Finset.univ.filter (fun i=>A.rawTail i∈T)

theorem mem_tailHits (i : Fin A.tail) :
    i∈tailHits A T ↔ A.rawTail i∈T := by simp [tailHits]

theorem blockHits_card_le : (blockHits A T).card≤A.exponents.length :=
  (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)

theorem tailHits_card_le : (tailHits A T).card≤A.tail :=
  (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)

def blockHitSlot (i : Fin A.exponents.length) (h : i∈blockHits A T) :
    Fin (blockHits A T).card :=
  ((blockHits A T).orderIsoOfFin rfl).symm ⟨i,h⟩

theorem blockHitSlot_le (i : Fin A.exponents.length) (h : i∈blockHits A T) :
    (blockHitSlot A T i h).1 ≤ i.1 := by
  have hle := fin_index_le_image ((blockHits A T).orderEmbOfFin rfl) (blockHitSlot A T i h)
  rw [show (blockHits A T).orderEmbOfFin rfl (blockHitSlot A T i h)=i from
    congrArg Subtype.val (((blockHits A T).orderIsoOfFin rfl).apply_symm_apply ⟨i,h⟩)] at hle
  exact hle

def blockCompressedIndex (i : Fin A.exponents.length) (h : i∈blockHits A T) :
    Fin A.exponents.length :=
  Fin.castLE (blockHits_card_le A T) (blockHitSlot A T i h)

theorem blockCompressedIndex_strict (i j : Fin A.exponents.length)
    (hi : i∈blockHits A T) (hj : j∈blockHits A T) (h : i<j) :
    blockCompressedIndex A T i hi<blockCompressedIndex A T j hj :=
  (Fin.strictMono_castLE (blockHits_card_le A T))
    (((blockHits A T).orderIsoOfFin rfl).symm.strictMono h)

theorem blockWidth_fits (i : Fin A.exponents.length) (h : i∈blockHits A T) :
    width Es i≤width Es (blockCompressedIndex A T i h) :=
  (Ordinal.opow_le_opow_iff_right one_lt_omega0).mpr
    (A.descending.rel_get_of_le (blockHitSlot_le A T i h))

def tailHitSlot (i : Fin A.tail) (h : i∈tailHits A T) : Fin (tailHits A T).card :=
  ((tailHits A T).orderIsoOfFin rfl).symm ⟨i,h⟩

theorem tailHitSlot_strict (i j : Fin A.tail) (hi : i∈tailHits A T) (hj : j∈tailHits A T) (h : i<j) :
    tailHitSlot A T i hi<tailHitSlot A T j hj :=
  ((tailHits A T).orderIsoOfFin rfl).symm.strictMono h

theorem activeBlock (r : T) (hr : r.1.1<S) :
    chooseBlock Es ⟨r.1.1,hr⟩∈blockHits A T :=
  (mem_blockHits A T _).2 ⟨r.1,r.2,chooseBlock_bounds Es _⟩

theorem activeTail (r : T) (hr : S≤r.1.1) :
    A.tailDigit r.1 hr∈tailHits A T := by
  apply (mem_tailHits A T _).2
  rw [A.tailDigit_back]
  exact r.2

local notation "BK" => Finset.card (blockHits A T)
local notation "TK" => Finset.card (tailHits A T)

/-- Compress the active infinite blocks to the first BK original blocks.
A later block fits the earlier one because the expanded powers descend.
The tail is compressed by the actual finite sorted selected digits. -/
def compressChosen (r : T) : Rank (start Es BK+(TK : Ordinal.{u})) :=
  if hr : r.1.1<S then
    let x : Rank S := ⟨r.1.1,hr⟩
    let i := chooseBlock Es x
    let hit := activeBlock A T r hr
    let j := blockCompressedIndex A T i hit
    ⟨start Es j.1+(blockOffset Es x).1,
      (add_lt_add_right ((blockOffset Es x).2.trans_le (blockWidth_fits A T i hit)) _).trans_le
        ((start_end Es j).symm.le.trans
          ((start_mono Es (Nat.succ_le_iff.mpr (blockHitSlot A T i hit).2)).trans le_self_add))⟩
  else
    let i := A.tailDigit r.1 (le_of_not_gt hr)
    let j := tailHitSlot A T i (activeTail A T r (le_of_not_gt hr))
    ⟨start Es BK+(j.1 : Ordinal.{u}),show start Es BK+(j.1 : Ordinal.{u}) < start Es BK+(TK : Ordinal.{u})
      from add_lt_add_right (Nat.cast_lt.mpr j.2) _⟩

theorem compressChosen_strictMono : StrictMono (compressChosen A T) := by
  intro r s h
  unfold compressChosen
  by_cases hr : r.1.1<S
  · rw [dite_eq_left hr]
    by_cases hs : s.1.1<S
    · rw [dite_eq_left hs]
      let x : Rank S := ⟨r.1.1,hr⟩
      let y : Rank S := ⟨s.1.1,hs⟩
      let i := chooseBlock Es x
      let j := chooseBlock Es y
      let hi : i∈blockHits A T := activeBlock A T r hr
      let hj : j∈blockHits A T := activeBlock A T s hs
      let i' := blockCompressedIndex A T i hi
      let j' := blockCompressedIndex A T j hj
      change start Es i'.1+(blockOffset Es x).1 < start Es j'.1+(blockOffset Es y).1
      have hxy : x<y := h
      rcases (blockChoose_monotone Es hxy.le).lt_or_eq with hl|he
      · have c := blockCompressedIndex_strict A T i j hi hj hl
        have obs : start Es i'.1+(blockOffset Es x).1<start Es (i'.1+1) := by
          rw [start_end]
          exact add_lt_add_right ((blockOffset Es x).2.trans_le (blockWidth_fits A T i hi)) _
        exact obs.trans_le ((start_mono Es (Nat.succ_le_iff.mpr c)).trans le_self_add)
      · have ije : i'=j' := by
          change blockCompressedIndex A T i hi=blockCompressedIndex A T j hj
          congr 1
        have ev : (blockOffset Es x).1<(blockOffset Es y).1 := by
          change x.1-start Es (chooseBlock Es x).1<y.1-start Es (chooseBlock Es y).1
          have hEq : chooseBlock Es x=chooseBlock Es y := he
          rw [←hEq]
          have hx := (chooseBlock_bounds Es x).1
          have hy : start Es (chooseBlock Es x).1≤y.1 := hx.trans hxy.le
          have hs : start Es (chooseBlock Es x).1+(x.1-start Es (chooseBlock Es x).1) <
              start Es (chooseBlock Es x).1+(y.1-start Es (chooseBlock Es x).1) := by
            rwa [Ordinal.add_sub_cancel_of_le hx,Ordinal.add_sub_cancel_of_le hy]
          exact (add_lt_add_iff_left _).mp hs
        rw [ije]
        exact add_lt_add_right ev _
    · rw [dite_eq_right hs]
      let x : Rank S := ⟨r.1.1,hr⟩
      let i := chooseBlock Es x
      let hi : i∈blockHits A T := activeBlock A T r hr
      let j := blockCompressedIndex A T i hi
      let k := tailHitSlot A T (A.tailDigit s.1 (le_of_not_gt hs)) (activeTail A T s (le_of_not_gt hs))
      change start Es j.1+(blockOffset Es x).1 < start Es BK+(k.1 : Ordinal.{u})
      have K : start Es j.1+(blockOffset Es x).1<start Es (j.1+1) := by
        rw [start_end]
        exact add_lt_add_right ((blockOffset Es x).2.trans_le (blockWidth_fits A T i hi)) _
      exact K.trans_le ((start_mono Es (Nat.succ_le_iff.mpr (blockHitSlot A T i hi).2)).trans le_self_add)
  · have hs : ¬s.1.1<S := not_lt_of_ge ((le_of_not_gt hr).trans h.le)
    rw [dite_eq_right hr,dite_eq_right hs]
    have H : A.tailDigit r.1 (le_of_not_gt hr) < A.tailDigit s.1 (le_of_not_gt hs) := by
      apply A.rawTail_strictMono.lt_iff_lt.mp
      rw [A.tailDigit_back,A.tailDigit_back]
      exact h
    let i := tailHitSlot A T (A.tailDigit r.1 (le_of_not_gt hr)) (activeTail A T r (le_of_not_gt hr))
    let j := tailHitSlot A T (A.tailDigit s.1 (le_of_not_gt hs)) (activeTail A T s (le_of_not_gt hs))
    change start Es BK+(i.1 : Ordinal.{u})<start Es BK+(j.1 : Ordinal.{u})
    exact add_lt_add_right (Nat.cast_lt.mpr (tailHitSlot_strict A T _ _ _ _ H)) _

theorem chosen_rank_capacity {b : Ordinal.{u}} (e : T ≃o Rank b) :
    b≤start Es BK+(TK : Ordinal.{u}) :=
  rank_order_le (OrderEmbedding.ofStrictMono (fun r=>compressChosen A T (e.symm r))
    ((compressChosen_strictMono A T).comp e.symm.strictMono))

end
end DegreeOrdinal
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.DegreeOrdinal.chosen_rank_capacity
