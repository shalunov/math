import IUPrintedDegreeCNFSlotsStock

universe u
namespace InvariantsUniversality.Chapter4.Interval
namespace DegreeOrdinal
open Ordinal Order Set Function
open scoped Classical
noncomputable section
set_option maxHeartbeats 2900000

variable {a : Ordinal.{u}} (A : DegreeCNF a)
local notation "Full" => sums A.exponents

def tailRankMap (r : Rank (A.tail : Ordinal.{u})) : Rank a :=
  A.rawTail ((printedFiniteRankOrderIso A.tail).symm r)

theorem tailRankMap_value (r : Rank (A.tail : Ordinal.{u})) :
    (tailRankMap A r).1=Full+r.1 := by
  change Full+(printedRankNumber A.tail r : Ordinal.{u})=Full+r.1
  rw [printedRankNumber_cast]

theorem tailRankMap_strictMono : StrictMono (tailRankMap A) := by
  intro r s h
  change (tailRankMap A r).1<(tailRankMap A s).1
  rw [tailRankMap_value,tailRankMap_value]
  have hr : r.1<s.1 := h
  exact add_lt_add_right hr _

theorem tailRankMap_adjacent (r s : Rank (A.tail : Ordinal.{u})) :
    (tailRankMap A s).1=(tailRankMap A r).1+1 ↔ s.1=r.1+1 := by
  rw [tailRankMap_value,tailRankMap_value,add_assoc,add_right_inj]

theorem tailRankMap_back (r : Rank a) (hr : Full≤r.1) :
    tailRankMap A (printedFiniteRank A.tail (A.tailDigit r hr))=r := by
  unfold tailRankMap
  rw [←printedFiniteRankOrderIso_apply,OrderIso.symm_apply_apply,A.tailDigit_back]

theorem tailRankMap_inverse (r : Rank (A.tail : Ordinal.{u})) :
    printedFiniteRank A.tail (A.tailDigit (tailRankMap A r) (A.rawTail_lower _))=r :=
  (tailRankMap_strictMono A).injective (tailRankMap_back A _ _)

theorem tailRankMap_bad_bound (r : Rank (A.tail : Ordinal.{u})) :
    (tailRankMap A r).1+1<a ↔ r.1+1<(A.tail : Ordinal.{u}) := by
  rw [tailRankMap_value,add_assoc]
  simpa only [A.height] using (add_lt_add_iff_left (a:=Full) (b:=r.1+1) (c:=(A.tail : Ordinal.{u})))

def tailSymbol (p : PrintedPairSymbols (A.tail : Ordinal.{u})) : PrintedPairSymbols a :=
  ⟨(tailRankMap A p.1.1,p.1.2),
    p.2.imp id ((tailRankMap_bad_bound A p.1.1).2)⟩

theorem tailSymbol_injective : Injective (tailSymbol A) := by
  intro x y h
  have hL := congrArg (fun n : PrintedPairSymbols a=>n.1.1) h
  have hR := congrArg (fun n : PrintedPairSymbols a=>n.1.2) h
  exact Subtype.ext (Prod.ext ((tailRankMap_strictMono A).injective hL) hR)

def readTailSymbol (p : PrintedPairSymbols a) (hp : Full≤p.1.1.1) :
    PrintedPairSymbols (A.tail : Ordinal.{u}) :=
  ⟨(printedFiniteRank A.tail (A.tailDigit p.1.1 hp),p.1.2),p.2.imp id (fun h=>by
    have hT := tailRankMap_bad_bound A (printedFiniteRank A.tail (A.tailDigit p.1.1 hp))
    rw [tailRankMap_back] at hT
    exact hT.mp h)⟩

theorem tailSymbol_back (p : PrintedPairSymbols a) (hp : Full≤p.1.1.1) :
    tailSymbol A (readTailSymbol A p hp)=p := by
  apply Subtype.ext
  exact Prod.ext (tailRankMap_back A _ _) rfl

theorem readTailSymbol_back (p : PrintedPairSymbols (A.tail : Ordinal.{u})) :
    readTailSymbol A (tailSymbol A p) (A.rawTail_lower _)=p :=
  tailSymbol_injective A (tailSymbol_back A _ _)

theorem tailForced_up (T : Set (Rank a)) (p : PrintedPairSymbols (A.tail : Ordinal.{u}))
    (h : p∈PrintedForcedAlphabet (tailRankMap A ⁻¹' T)) :
    tailSymbol A p∈PrintedForcedAlphabet T := by
  refine ⟨h.1,?_⟩
  intro hh
  obtain ⟨r,hr,er⟩ := h.2 hh
  exact ⟨tailRankMap A r,hr,(tailRankMap_adjacent A p.1.1 r).2 er⟩

theorem tailForced_down (T : Set (Rank a)) (p : PrintedPairSymbols a) (hp : Full≤p.1.1.1)
    (h : p∈PrintedForcedAlphabet T) :
    readTailSymbol A p hp∈PrintedForcedAlphabet (tailRankMap A ⁻¹' T) := by
  refine ⟨?_,?_⟩
  · change tailRankMap A (printedFiniteRank A.tail (A.tailDigit p.1.1 hp))∈T
    rw [tailRankMap_back]
    exact h.1
  · intro hb
    obtain ⟨r,hr,er⟩ := h.2 hb
    have hs : Full≤r.1 := hp.trans ((le_self_add : p.1.1.1≤p.1.1.1+1).trans_eq er.symm)
    let j := printedFiniteRank A.tail (A.tailDigit r hs)
    have hh : tailRankMap A j=r := tailRankMap_back A _ _
    have ee : (tailRankMap A j).1=(tailRankMap A (readTailSymbol A p hp).1.1).1+1 := by
      rw [hh]
      change r.1=(tailRankMap A (printedFiniteRank A.tail (A.tailDigit p.1.1 hp))).1+1
      rwa [tailRankMap_back]
    refine ⟨j,?_,(tailRankMap_adjacent A _ _).1 ee⟩
    change tailRankMap A j∈T
    rwa [hh]
  
end
end DegreeOrdinal
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.DegreeOrdinal.tailForced_down
