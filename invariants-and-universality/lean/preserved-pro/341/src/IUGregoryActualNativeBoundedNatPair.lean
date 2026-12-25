import IUGregoryActualTaggedSquareLinearRosterBounded
import IUGregoryActualNumeralBind
import IUGregoryActualRawNumeralDomainRead
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

open Set Function
open scoped Classical
universe u
namespace InvariantsUniversality.GregoryFragment

/-- One actual, finite witness for a single Nat.pair read. The
outer pair stores the tagged target roster and its physical
bijection with the output numeral. No global arithmetic graph
is required. -/
def RawNatPairCertificate {D : Type u} (R : D→D→Prop)
    (a b m cert z o t : D) : Prop :=
  ∃ bag g, ModelsSetPair R cert bag g ∧
    (if R a b then RawSquareLinearRoster R b a z z o t bag
      else RawSquareLinearRoster R a a b z o t bag) ∧
    RawBijectionOnMembers R m bag g

namespace DeltaFormula

def rawNatPairBranchF {n : ℕ} (a b z o t bag : Fin n) : DeltaFormula n :=
  ((DeltaFormula.mem a b).and (rawSquareLinearRosterF b a z z o t bag)).bOr
    ((DeltaFormula.mem a b).neg.and (rawSquareLinearRosterF a a b z o t bag))

theorem realize_rawNatPairBranchF {D : Type u} (R : D→D→Prop)
    {n : ℕ} (a b z o t bag : Fin n) (v : Fin n→D) :
    (rawNatPairBranchF a b z o t bag).realize R v ↔
      (if R (v a) (v b) then RawSquareLinearRoster R (v b) (v a) (v z) (v z) (v o) (v t) (v bag)
        else RawSquareLinearRoster R (v a) (v a) (v b) (v z) (v o) (v t) (v bag)) := by
  simp only [rawNatPairBranchF,realize_bOr,DeltaFormula.realize,realize_rawSquareLinearRosterF]
  by_cases h : R (v a) (v b) <;> simp [h]

def rawNatPairAtTagsF {n : ℕ} (a b m cert z o t : Fin n) : DeltaFormula n :=
  bindActualPair cert (fun u bag g =>
    (rawNatPairBranchF (u a) (u b) (u z) (u o) (u t) bag).and
      (rawBijectionOnMembersF (u m) bag g))

theorem realize_rawNatPairAtTagsF {D : Type u} (R : D→D→Prop)
    {n : ℕ} (a b m cert z o t : Fin n) (v : Fin n→D) :
    (rawNatPairAtTagsF a b m cert z o t).realize R v ↔
      RawNatPairCertificate R (v a) (v b) (v m) (v cert) (v z) (v o) (v t) :=
  realize_bindActualPair_of_exactRead R cert _ v _ (fun i bag j g => by
    simp only [DeltaFormula.realize,realize_rawNatPairBranchF,realize_rawBijectionOnMembersF,
      Fin.snoc_castSucc,Fin.snoc_last])

/-- Slots are omega, the two input numeral addresses, output
numeral address, and one physically formed certificate. Fixed
tags zero, one and two are read inside the same actual omega. -/
def rawNatPairF {n : ℕ} (om a b m cert : Fin n) : DeltaFormula n :=
  ((DeltaFormula.mem a om).and ((DeltaFormula.mem b om).and (DeltaFormula.mem m om))).and
    (bindActualNumeralF 0 om (fun p z =>
      bindActualNumeralF 1 (p om) (fun q o =>
        bindActualNumeralF 2 (q (p om)) (fun r t =>
          rawNatPairAtTagsF (r (q (p a))) (r (q (p b))) (r (q (p m))) (r (q (p cert)))
            (r (q z)) (r o) t))))

theorem realize_rawNatPairF {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega : ℕ}
    (H : OmegaStandard E nums omega)
    (ext : ∀ x y,(∀ u,rawMem E u x ↔ rawMem E u y)→x=y)
    {n : ℕ} (om a b m cert : Fin n) (v : Fin n→ℕ) (hOm : v om=omega) :
    (rawNatPairF om a b m cert).realize (rawMem E) v ↔
      (rawMem E (v a) omega ∧ rawMem E (v b) omega ∧ rawMem E (v m) omega) ∧
        RawNatPairCertificate (rawMem E) (v a) (v b) (v m) (v cert) (nums 0) (nums 1) (nums 2) := by
  simp only [rawNatPairF,DeltaFormula.realize]
  have h1 : (Fin.snoc v (nums 0) : Fin (n+1)→ℕ) om.castSucc=omega := by
    simpa only [Fin.snoc_castSucc] using hOm
  have h2 : (Fin.snoc (Fin.snoc v (nums 0) : Fin (n+1)→ℕ) (nums 1) : Fin (n+1+1)→ℕ)
      om.castSucc.castSucc=omega := by
    simpa only [Fin.snoc_castSucc] using hOm
  rw [realize_bindActualNumeralF H ext 0 _ _ _ hOm,
    realize_bindActualNumeralF H ext 1 _ _ _ h1,
    realize_bindActualNumeralF H ext 2 _ _ _ h2]
  simp only [hOm,realize_rawNatPairAtTagsF,Fin.snoc_castSucc,Fin.snoc_last]

end DeltaFormula


abbrev NatPairSquareWidth (a b : ℕ) : ℕ := if a<b then b else a
abbrev NatPairLastWidth (a b : ℕ) : ℕ := if a<b then 0 else b

abbrev NatPairFiniteSlots (a b : ℕ) :=
  (Fin (NatPairSquareWidth a b) × Fin (NatPairSquareWidth a b)) ⊕
    (Fin a ⊕ Fin (NatPairLastWidth a b))

theorem natPairFiniteSlots_card (a b : ℕ) : Fintype.card (NatPairFiniteSlots a b) = Nat.pair a b := by
  by_cases h : a<b
  · simp only [NatPairFiniteSlots,NatPairSquareWidth,NatPairLastWidth,Nat.pair,ite_eq_left h,
      Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Nat.add_zero]
  · simp only [NatPairFiniteSlots,NatPairSquareWidth,NatPairLastWidth,Nat.pair,ite_eq_right h,
      Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Nat.add_assoc]

noncomputable def OmegaStandard.natPairFiniteSlotsEquiv
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega : ℕ} (H : OmegaStandard E nums omega) (a b : ℕ) :
    NatPairFiniteSlots a b ≃
      RawSquareLinearSlots (rawMem E) (nums (NatPairSquareWidth a b)) (nums a) (nums (NatPairLastWidth a b)) :=
  ((H.rawNumeralMembersEquiv _).prodCongr (H.rawNumeralMembersEquiv _)).sumCongr
    ((H.rawNumeralMembersEquiv _).sumCongr (H.rawNumeralMembersEquiv _))

namespace OmegaStandard

variable {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega : ℕ} (H : OmegaStandard E nums omega)
include H

theorem actual_rawNatPairCertificate_sound
    (ext : ∀ x y,(∀ u,rawMem E u x ↔ rawMem E u y)→x=y) {a b m cert : ℕ}
    (ok : RawNatPairCertificate (rawMem E) (nums a) (nums b) (nums m) cert (nums 0) (nums 1) (nums 2)) :
    m=Nat.pair a b := by
  obtain ⟨bag,g,_,roster,bij⟩ := ok
  have exactRoster : RawSquareLinearRoster (rawMem E) (nums (NatPairSquareWidth a b))
      (nums a) (nums (NatPairLastWidth a b)) (nums 0) (nums 1) (nums 2) bag := by
    by_cases h : a<b <;> simpa [NatPairSquareWidth,NatPairLastWidth,H.raw_num_mem_num_iff,h] using roster
  have align := exactRoster.equiv ext (fun h=>Nat.zero_ne_one (H.nat_injective h))
    (fun h=>(by decide : (0 : ℕ) ≠ 2) (H.nat_injective h))
    (fun h=>(by decide : (1 : ℕ) ≠ 2) (H.nat_injective h))
  let e : Fin m ≃ NatPairFiniteSlots a b :=
    (H.rawNumeralMembersEquiv m).trans (bij.equiv.trans
      (align.symm.trans (H.natPairFiniteSlotsEquiv a b).symm))
  simpa only [Fintype.card_fin,natPairFiniteSlots_card] using Fintype.card_congr e

theorem actual_rawNatPairCertificate_exists
    (ext : ∀ x y,(∀ u,rawMem E u x ↔ rawMem E u y)→x=y)
    (pair : ∀ x y,∃ q,ModelsSetPair (rawMem E) q x y)
    (ins : HasInternalInsert (rawMem E)) (a b : ℕ) :
    ∃ cert, RawNatPairCertificate (rawMem E) (nums a) (nums b) (nums (Nat.pair a b))
      cert (nums 0) (nums 1) (nums 2) := by
  let R := rawMem E
  let Sq := nums (NatPairSquareWidth a b)
  let Tail := nums (NatPairLastWidth a b)
  let slots := H.natPairFiniteSlotsEquiv a b
  have empty (x : ℕ) : ¬R x (nums 0) := fun h=>Bool.false_ne_true ((H.1 x).symm.trans h)
  let : Fintype (RawSquareLinearSlots R Sq (nums a) Tail) := Fintype.ofEquiv _ slots
  obtain ⟨bag,roster⟩ := RawSquareLinearRoster.exists_physical
    (s:=Sq) (a:=nums a) (b:=Tail) (z:=nums 0) (o:=nums 1) (t:=nums 2) (nums 0) empty ins pair
  let native := H.rawNumeralMembersEquiv (Nat.pair a b)
  let finite : NatPairFiniteSlots a b ≃ Fin (Nat.pair a b) :=
    Fintype.equivFinOfCardEq (natPairFiniteSlots_card a b)
  let toBag := finite.symm.trans (slots.trans
    (roster.equiv ext (fun h=>Nat.zero_ne_one (H.nat_injective h))
      (fun h=>(by decide : (0 : ℕ) ≠ 2) (H.nat_injective h))
      (fun h=>(by decide : (1 : ℕ) ≠ 2) (H.nat_injective h))))
  obtain ⟨g,bij⟩ := RawBijectionOnMembers.exists_of_actual_finite_equiv
    (nums 0) empty ins pair native (native.symm.trans toBag)
  obtain ⟨cert,hcert⟩ := pair bag g
  refine ⟨cert,bag,g,hcert,?_ ,bij⟩
  by_cases h : a<b <;>
    simpa [Sq,Tail,NatPairSquareWidth,NatPairLastWidth,H.raw_num_mem_num_iff,h] using roster

theorem actual_natPair_bounded_read_sound
    (ext : ∀ x y,(∀ u,rawMem E u x ↔ rawMem E u y)→x=y)
    {n : ℕ} (om a b m cert : Fin n) (v : Fin n→ℕ) (hOm : v om=omega)
    (ok : (DeltaFormula.rawNatPairF om a b m cert).realize (rawMem E) v) :
    ∃ k l, v a=nums k ∧ v b=nums l ∧ v m=nums (Nat.pair k l) := by
  obtain ⟨⟨ha,hb,hm⟩,read⟩ := (DeltaFormula.realize_rawNatPairF H ext om a b m cert v hOm).mp ok
  obtain ⟨k,hk⟩ := (H.2.2 _).mp ha
  obtain ⟨l,hl⟩ := (H.2.2 _).mp hb
  obtain ⟨q,hq⟩ := (H.2.2 _).mp hm
  rw [hk,hl,hq] at read
  exact ⟨k,l,hk,hl,hq.trans (congrArg nums (H.actual_rawNatPairCertificate_sound ext read))⟩

theorem actual_natPair_bounded_read_exists
    (ext : ∀ x y,(∀ u,rawMem E u x ↔ rawMem E u y)→x=y)
    (pair : ∀ x y,∃ q,ModelsSetPair (rawMem E) q x y)
    (ins : HasInternalInsert (rawMem E)) (a b : ℕ) :
    ∃ cert, (DeltaFormula.rawNatPairF 0 1 2 3 4).realize (rawMem E)
      (![omega,nums a,nums b,nums (Nat.pair a b),cert] : Fin 5→ℕ) := by
  obtain ⟨cert,read⟩ := H.actual_rawNatPairCertificate_exists ext pair ins a b
  let v : Fin 5→ℕ := ![omega,nums a,nums b,nums (Nat.pair a b),cert]
  refine ⟨cert,(DeltaFormula.realize_rawNatPairF H ext 0 1 2 3 4 v rfl).mpr ?_⟩
  exact ⟨⟨(H.2.2 _).mpr ⟨a,rfl⟩,(H.2.2 _).mpr ⟨b,rfl⟩,
    (H.2.2 _).mpr ⟨Nat.pair a b,rfl⟩⟩,read⟩

/-- Formation at arbitrary selected slots, with one fresh certificate
slot appended to the actual assignment. This avoids choosing a
new ambient assignment for an older upper-transport witness. -/
theorem actual_natPair_bounded_read_exists_at_slots
    (ext : ∀ x y,(∀ u,rawMem E u x ↔ rawMem E u y)→x=y)
    (pair : ∀ x y,∃ q,ModelsSetPair (rawMem E) q x y)
    (ins : HasInternalInsert (rawMem E))
    {n : ℕ} (om a b m : Fin n) (v : Fin n→ℕ) (hOm : v om=omega)
    (k l : ℕ) (ha : v a=nums k) (hb : v b=nums l) (hm : v m=nums (Nat.pair k l)) :
    ∃ cert, (DeltaFormula.rawNatPairF om.castSucc a.castSucc b.castSucc m.castSucc (Fin.last n)).realize
      (rawMem E) (Fin.snoc v cert) := by
  obtain ⟨cert,read⟩ := H.actual_rawNatPairCertificate_exists ext pair ins k l
  have hOm' : (Fin.snoc v cert : Fin (n+1)→ℕ) om.castSucc=omega := by simpa only [Fin.snoc_castSucc] using hOm
  refine ⟨cert,(DeltaFormula.realize_rawNatPairF H ext _ _ _ _ _ (Fin.snoc v cert) hOm').mpr ?_⟩
  simp only [Fin.snoc_castSucc,Fin.snoc_last,ha,hb,hm]
  exact ⟨⟨(H.2.2 _).mpr ⟨k,rfl⟩,(H.2.2 _).mpr ⟨l,rfl⟩,
    (H.2.2 _).mpr ⟨Nat.pair k l,rfl⟩⟩,read⟩

end OmegaStandard
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.realize_rawNatPairF
#print axioms InvariantsUniversality.GregoryFragment.OmegaStandard.actual_natPair_bounded_read_sound
#print axioms InvariantsUniversality.GregoryFragment.OmegaStandard.actual_natPair_bounded_read_exists
#print axioms InvariantsUniversality.GregoryFragment.OmegaStandard.actual_natPair_bounded_read_exists_at_slots
