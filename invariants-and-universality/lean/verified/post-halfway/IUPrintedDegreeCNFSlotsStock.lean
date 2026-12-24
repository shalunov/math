import IUPrintedDegreeCNFStock
import IUPrintedFiniteForcedAlphabetCountStock

universe u
namespace InvariantsUniversality.Chapter4.Interval
namespace DegreeOrdinal
open Ordinal Order Set Function
open scoped Classical
noncomputable section
set_option maxHeartbeats 2900000

def width (E : List Ordinal.{u}) (i : Fin E.length) : Ordinal.{u} := ω^(E.get i)

theorem start_end (E : List Ordinal.{u}) (i : Fin E.length) :
    start E (i.1+1)=start E i.1+width E i := start_next E i

theorem start_finEnd_le (E : List Ordinal.{u}) (i : Fin E.length) :
    start E (i.1+1)≤sums E := by
  rw [←start_top]
  exact start_mono E (Nat.succ_le_iff.mpr i.2)

theorem exists_block (E : List Ordinal.{u}) (o : Ordinal.{u}) (ho : o<sums E) :
    ∃ i : Fin E.length,start E i.1≤o ∧ o<start E (i.1+1) := by
  have Z : ∃ k : ℕ,o<start E k := ⟨E.length,(start_top E).symm ▸ ho⟩
  let k := Nat.find Z
  have hTop : k≤E.length := Nat.find_min' Z ((start_top E).symm ▸ ho)
  have kz : k≠0 := by
    intro he
    have h : o<start E 0 := he ▸ Nat.find_spec Z
    exact (not_lt_zero h)
  let i : Fin E.length := ⟨k-1,by omega⟩
  have h : i.1+1=k := by change k-1+1=k; omega
  exact ⟨i,le_of_not_gt (Nat.find_min Z (show i.1<k from by omega)),h ▸ Nat.find_spec Z⟩

theorem block_unique (E : List Ordinal.{u}) (o : Ordinal.{u}) (i j : Fin E.length)
    (hi : start E i.1≤o ∧ o<start E (i.1+1)) (hj : start E j.1≤o ∧ o<start E (j.1+1)) : i=j := by
  rcases lt_trichotomy i j with h|h|h
  · exact (hi.2.not_ge ((start_mono E (Nat.succ_le_iff.mpr h)).trans hj.1)).elim
  · exact h
  · exact (hj.2.not_ge ((start_mono E (Nat.succ_le_iff.mpr h)).trans hi.1)).elim

def chooseBlock (E : List Ordinal.{u}) (r : Rank (sums E)) : Fin E.length :=
  (exists_block E r.1 r.2).choose

theorem chooseBlock_bounds (E : List Ordinal.{u}) (r : Rank (sums E)) :
    start E (chooseBlock E r).1≤r.1 ∧ r.1<start E ((chooseBlock E r).1+1) :=
  (exists_block E r.1 r.2).choose_spec

theorem placeBlock_lookup (E : List Ordinal.{u}) (i : Fin E.length) (t : Rank (width E i)) :
    start E i.1≤start E i.1+t.1 ∧ start E i.1+t.1<start E (i.1+1) := by
  refine ⟨le_self_add,?_⟩
  rw [start_end]
  exact add_lt_add_right t.2 _

def blockEmbed (E : List Ordinal.{u}) (i : Fin E.length) (t : Rank (width E i)) :
    Rank (sums E) :=
  ⟨start E i.1+t.1,(placeBlock_lookup E i t).2.trans_le (start_finEnd_le E i)⟩

theorem blockEmbed_choose (E : List Ordinal.{u}) (i : Fin E.length) (t : Rank (width E i)) :
    chooseBlock E (blockEmbed E i t)=i :=
  block_unique E _ _ _ (chooseBlock_bounds E _) (placeBlock_lookup E i t)

def blockOffset (E : List Ordinal.{u}) (r : Rank (sums E)) : Rank (width E (chooseBlock E r)) :=
  ⟨r.1-start E (chooseBlock E r).1,by
    have ⟨lo,hi⟩ := chooseBlock_bounds E r
    rw [start_end] at hi
    exact (Ordinal.sub_lt_of_le lo).mpr hi⟩

theorem blockOffset_back (E : List Ordinal.{u}) (r : Rank (sums E)) :
    blockEmbed E (chooseBlock E r) (blockOffset E r)=r :=
  Subtype.ext (Ordinal.add_sub_cancel_of_le (chooseBlock_bounds E r).1)

theorem blockChoose_monotone (E : List Ordinal.{u}) : Monotone (chooseBlock E) := by
  intro x y hxy
  by_contra! hx
  have hm := start_mono E (Nat.succ_le_iff.mpr hx)
  have h := (chooseBlock_bounds E y).2.trans_le (hm.trans (chooseBlock_bounds E x).1)
  exact h.not_ge hxy

theorem block_lt_by_block {E : List Ordinal.{u}} {i j : Fin E.length}
    (h : i<j) (r : Rank (width E i)) (s : Rank (width E j)) :
    blockEmbed E i r<blockEmbed E j s :=
  (placeBlock_lookup E i r).2.trans_le ((start_mono E (Nat.succ_le_iff.mpr h)).trans (placeBlock_lookup E j s).1)

theorem rank_order_le {a b : Ordinal.{u}} (f : Rank a ↪o Rank b) : a≤b := by
  apply Ordinal.lift_le.mp
  rw [←Ordinal.type_lt_Iio,←Ordinal.type_lt_Iio]
  exact Ordinal.type_le_iff'.mpr ⟨RelEmbedding.ofMonotone f (fun _ _ h=>f.strictMono h)⟩

variable {a : Ordinal.{u}} (A : DegreeCNF a)
local notation "E" => A.exponents

def DegreeCNF.rawBlock (i : Fin A.exponents.length) (r : Rank (width E i)) : Rank a :=
  ⟨(blockEmbed E i r).1,(blockEmbed E i r).2.trans_le (le_self_add.trans_eq A.height)⟩

def DegreeCNF.rawTail (i : Fin A.tail) : Rank a :=
  ⟨sums E+(i.1 : Ordinal.{u}),(add_lt_add_right (Nat.cast_lt.mpr i.2) _).trans_eq A.height⟩

theorem DegreeCNF.rawTail_lower (i : Fin A.tail) : sums E≤(A.rawTail i).1 := le_self_add

def DegreeCNF.tailDigit (r : Rank a) (h : sums E≤r.1) : Fin A.tail :=
  (printedFiniteRankOrderIso A.tail).symm ⟨r.1-sums E,
    (Ordinal.sub_lt_of_le h).mpr (A.height.symm ▸ r.2)⟩

theorem DegreeCNF.tailDigit_back (r : Rank a) (h : sums E≤r.1) :
    A.rawTail (A.tailDigit r h)=r := by
  apply Subtype.ext
  change sums E+(printedRankNumber A.tail ⟨r.1-sums E,_⟩ : Ordinal.{u})=r.1
  rw [printedRankNumber_cast,Ordinal.add_sub_cancel_of_le h]

theorem DegreeCNF.rawTail_strictMono : StrictMono A.rawTail := by
  intro i j h
  change sums E+(i.1 : Ordinal.{u})<sums E+(j.1 : Ordinal.{u})
  exact add_lt_add_right (Nat.cast_lt.mpr h) _

theorem DegreeCNF.tailDigit_rawTail (i : Fin A.tail) :
    A.tailDigit (A.rawTail i) (A.rawTail_lower i)=i :=
  A.rawTail_strictMono.injective (A.tailDigit_back _ _)

end
end DegreeOrdinal
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.DegreeOrdinal.exists_block
