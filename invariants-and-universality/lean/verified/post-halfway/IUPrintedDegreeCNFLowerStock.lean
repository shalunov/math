import IUPrintedDegreeCNFCapacityStock
import IUPrintedDegreeCNFTailStock

universe u
namespace InvariantsUniversality.Chapter4.Interval
namespace DegreeOrdinal
open Ordinal Order Set Function
open Chapter4.FiberTests
open scoped Classical
noncomputable section
set_option maxHeartbeats 4800000

variable {a : Ordinal.{u}} (A : DegreeCNF a)
local notation "Es" => A.exponents
local notation "Full" => sums Es

abbrev CNFPalette := (Fin A.exponents.length × Bool) ⊕ PrintedPairSymbols (A.tail : Ordinal.{u})

instance : Finite (CNFPalette A) := by
  let _ : Finite (PrintedPairSymbols (A.tail : Ordinal.{u})) := Finite.of_injective
    (fun p=> (⟨printedFinitePairDigit A.tail p,printedFinitePairDigit_lt A.tail p⟩ : Fin (3*A.tail-1)))
    (fun _ _ h=>printedFinitePairDigit_injective A.tail (congrArg Fin.val h))
  let _ : Fintype (PrintedPairSymbols (A.tail : Ordinal.{u})) := Fintype.ofFinite _
  infer_instance

instance : MeasurableSpace (CNFPalette A) := ⊤
instance : DiscreteMeasurableSpace (CNFPalette A) := ⟨fun _=>trivial⟩

/-- Two colors per infinite block (I versus G or B), and a separate
literal symbol for each possible finite-tail level and kind. -/
def cnfWorst (p : PrintedPairSymbols a) : CNFPalette A :=
  if h : p.1.1.1<Full then
    .inl (chooseBlock Es ⟨p.1.1.1,h⟩,decide (p.1.2=.incomparable))
  else .inr (readTailSymbol A p (le_of_not_gt h))

theorem cnfWorst_infinite (r : Rank a) (i : Fin A.exponents.length)
    (hi : start Es i.1≤r.1 ∧ r.1<start Es (i.1+1)) (z : Bool) :
    ∃ p : PrintedPairSymbols a,p.1.1=r ∧ p.1.2≠.bad ∧ cnfWorst A p=.inl (i,z) := by
  let p : PrintedPairSymbols a := ⟨(r,if z then .incomparable else .good),Or.inl (by
    cases z <;> simp)⟩
  have hr : r.1<Full := hi.2.trans_le (start_finEnd_le Es i)
  have he : chooseBlock Es ⟨r.1,hr⟩=i :=
    block_unique Es _ _ _ (chooseBlock_bounds Es _) hi
  refine ⟨p,rfl,?_,?_⟩
  · cases z <;> simp [p]
  · change (if h : r.1<Full then Sum.inl (chooseBlock Es ⟨r.1,h⟩,
      decide ((if z then PrintedPairColorType.incomparable else .good)=.incomparable)) else _) = _
    rw [dite_eq_left hr,he]
    cases z <;> rfl

theorem cnfWorst_tail (p : PrintedPairSymbols (A.tail : Ordinal.{u})) :
    cnfWorst A (tailSymbol A p)=.inr p := by
  have hN : ¬(tailSymbol A p).1.1.1<Full := not_lt_of_ge (A.rawTail_lower _)
  simp only [cnfWorst,dite_eq_right hN,readTailSymbol_back]

theorem tail_hits_card (T : Set (Rank a)) :
    (tailRankMap A ⁻¹' T).ncard=(tailHits A T).card := by
  let e := printedFiniteRankOrderIso A.tail
  have he : tailRankMap A ⁻¹' T = e '' (↑(tailHits A T) : Set (Fin A.tail)) := by
    ext r
    constructor
    · intro h
      exact ⟨e.symm r,(mem_tailHits A T _).2 h,e.apply_symm_apply r⟩
    · rintro ⟨i,hi,rfl⟩
      have h := (mem_tailHits A T i).1 hi
      change A.rawTail (e.symm (e i))∈T
      rwa [OrderIso.symm_apply_apply]
  rw [he,e.injective.injOn.ncard_image,Set.ncard_coe_finset]

theorem finiteAlphabet_hits_lower (T : Set (Rank a)) :
    2*(tailHits A T).card+(2*(tailHits A T).card-A.tail-1)≤(PrintedForcedAlphabet (tailRankMap A ⁻¹' T)).ncard := by
  let U := tailRankMap A ⁻¹' T
  let l := (tailHits A T).card
  let _ : Finite (Rank (A.tail : Ordinal.{u})) := Finite.of_injective (printedFiniteRankOrderIso A.tail).symm
    (printedFiniteRankOrderIso A.tail).symm.injective
  let _ : Fintype U := Fintype.ofFinite _
  have hCard : Fintype.card U=l := by
    have h := tail_hits_card A T
    simpa only [←Nat.card_coe_set_eq,Nat.card_eq_fintype_card] using h
  let e := (Fintype.orderIsoFinOfCardEq U hCard).symm.trans (printedFiniteRankOrderIso l)
  exact printedFinite_forcedAlphabet_count_lower l A.tail U ⟨e⟩

/-- Exact numerical lower estimate on the finite worst palette, applied
to any forced set of physical ranks in the copy. -/
theorem cnfWorst_atLeast (T : Set (Rank a)) (F : Finset (CNFPalette A))
    (sub : cnfWorst A '' PrintedForcedAlphabet T ⊆ (↑F : Set (CNFPalette A))) :
    2*(blockHits A T).card+2*(tailHits A T).card+(2*(tailHits A T).card-A.tail-1)≤F.card := by
  let U := tailRankMap A ⁻¹' T
  let B := blockHits A T
  let _ : Finite (PrintedPairSymbols (A.tail : Ordinal.{u})) := Finite.of_injective
    (fun p=> (⟨printedFinitePairDigit A.tail p,printedFinitePairDigit_lt A.tail p⟩ : Fin (3*A.tail-1)))
    (fun _ _ h=>printedFinitePairDigit_injective A.tail (congrArg Fin.val h))
  let _ : Fintype (PrintedForcedAlphabet U) := Fintype.ofFinite _
  have aB (i : B) (z : Bool) : Sum.inl (i.1,z)∈F := by
    obtain ⟨r,hr,hi⟩ := (mem_blockHits A T i.1).1 i.2
    obtain ⟨p,e,hb,ec⟩ := cnfWorst_infinite A r i.1 hi z
    have hx : p∈PrintedForcedAlphabet T :=
      ⟨e.symm ▸ hr,fun h=>(hb h).elim⟩
    exact sub ⟨p,hx,ec⟩
  have aT (p : PrintedForcedAlphabet U) : Sum.inr p.1∈F :=
    sub ⟨tailSymbol A p.1,tailForced_up A T p.1 p.2,cnfWorst_tail A p.1⟩
  let inject (p : (B×Bool) ⊕ PrintedForcedAlphabet U) : F :=
    match p with
    | .inl (i,z) => ⟨.inl (i.1,z),aB i z⟩
    | .inr p => ⟨.inr p.1,aT p⟩
  have inj : Injective inject := by
    intro x y h
    have hp := congrArg (fun p : F=>p.1) h
    rcases x with ⟨i,z⟩|p <;> rcases y with ⟨j,w⟩|q
    · have e : (i.1,z)=(j.1,w) := Sum.inl.inj hp
      exact congrArg Sum.inl (Prod.ext (Subtype.ext (congrArg (fun p : Fin A.exponents.length×Bool=>p.1) e)) (congrArg (fun p : Fin A.exponents.length×Bool=>p.2) e))
    · cases hp
    · cases hp
    · exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj hp))
  have hLe := Nat.card_le_card_of_injective inject inj
  rw [Nat.card_sum,Nat.card_prod,Nat.card_eq_fintype_card (α:=Bool),Fintype.card_bool] at hLe
  have h' : B.card*2+(PrintedForcedAlphabet U).ncard≤F.card := by
    change B.card*2+Nat.card (PrintedForcedAlphabet U)≤F.card
    simpa only [Nat.card_eq_fintype_card (α:=B),Nat.card_eq_fintype_card (α:=F),Fintype.card_coe]
      using hLe
  have hn := finiteAlphabet_hits_lower A T
  change 2*(tailHits A T).card+(2*(tailHits A T).card-A.tail-1)≤(PrintedForcedAlphabet U).ncard at hn
  change (blockHits A T).card*2+(PrintedForcedAlphabet U).ncard≤F.card at h'
  omega

theorem cnfWorst_copy_bound {b : Ordinal.{u}}
    (M : InstantiatedPrintedIntervalTheorem b) (N : InstantiatedPrintedIntervalTheorem a)
    (cb : Countable (Rank b)) (ca : Countable (Rank a)) (hb : 0<b) (d : ℕ)
    (h : PrintedPairRestrictionFor N (ActualPrefix M b) d (cnfWorst A ∘ printedPairSymbol N.schedule)) :
    ∃ T : Set (Rank a),
      b≤start Es (blockHits A T).card+((tailHits A T).card : Ordinal.{u}) ∧
      2*(blockHits A T).card+2*(tailHits A T).card+(2*(tailHits A T).card-A.tail-1)≤d := by
  obtain ⟨_,_,⟨f,mf,hf,red⟩,F,hF,hC⟩ := h
  obtain ⟨T,⟨e⟩,hT⟩ := printed_forced_types_4_5_3_lower M N cb ca hb f mf red
  have sub : cnfWorst A '' PrintedForcedAlphabet T ⊆ (↑F : Set (CNFPalette A)) := by
    rintro _ ⟨p,hp,rfl⟩
    obtain ⟨j,rfl⟩ := hT hp
    exact hC _ (hf (mem_range_self j.1.1)) (hf (mem_range_self j.1.2))
  exact ⟨T,chosen_rank_capacity A T e,(cnfWorst_atLeast A T F sub).trans hF⟩

end
end DegreeOrdinal
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.DegreeOrdinal.cnfWorst_copy_bound
