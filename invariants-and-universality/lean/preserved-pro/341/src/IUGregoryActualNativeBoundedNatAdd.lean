import IUGregoryActualRawNumeralDomainRead
import IUGregoryActualTaggedSquareLinearRosterBounded
import IUGregoryActualNumeralBind
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

open Set Function
open scoped Classical
universe u
namespace InvariantsUniversality.GregoryFragment

/-- One physical certificate for variable addition. Its tagged
target roster has no square part and exactly two linear limbs. -/
def RawNatAddCertificate {D : Type u} (R : D→D→Prop)
    (a b sum cert z o t : D) : Prop :=
  ∃ bag g, ModelsSetPair R cert bag g ∧
    RawSquareLinearRoster R z a b z o t bag ∧ RawBijectionOnMembers R sum bag g

namespace DeltaFormula

def rawNatAddAtTagsF {n : ℕ} (a b sum cert z o t : Fin n) : DeltaFormula n :=
  bindActualPair cert (fun u bag g =>
    (rawSquareLinearRosterF (u z) (u a) (u b) (u z) (u o) (u t) bag).and
      (rawBijectionOnMembersF (u sum) bag g))

theorem realize_rawNatAddAtTagsF {D : Type u} (R : D→D→Prop)
    {n : ℕ} (a b sum cert z o t : Fin n) (v : Fin n→D) :
    (rawNatAddAtTagsF a b sum cert z o t).realize R v ↔
      RawNatAddCertificate R (v a) (v b) (v sum) (v cert) (v z) (v o) (v t) := by
  unfold rawNatAddAtTagsF RawNatAddCertificate
  refine realize_bindActualPair_of_exactRead R cert _ v _ ?_
  intro i bag j g
  simp only [DeltaFormula.realize,realize_rawSquareLinearRosterF,realize_rawBijectionOnMembersF,
    Fin.snoc_castSucc,Fin.snoc_last]

/-- Slots are actual omega, two inputs, their sum, and one
certificate. Tags are fixed actual numerals read inside omega. -/
def rawNatAddF {n : ℕ} (om a b sum cert : Fin n) : DeltaFormula n :=
  ((DeltaFormula.mem a om).and ((DeltaFormula.mem b om).and (DeltaFormula.mem sum om))).and
    (bindActualNumeralF 0 om (fun p z =>
      bindActualNumeralF 1 (p om) (fun q o =>
        bindActualNumeralF 2 (q (p om)) (fun r t =>
          rawNatAddAtTagsF (r (q (p a))) (r (q (p b))) (r (q (p sum))) (r (q (p cert)))
            (r (q z)) (r o) t))))

theorem realize_rawNatAddF {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega : ℕ}
    (H : OmegaStandard E nums omega)
    (ext : ∀ x y,(∀ u,rawMem E u x ↔ rawMem E u y)→x=y)
    {n : ℕ} (om a b sum cert : Fin n) (v : Fin n→ℕ) (hOm : v om=omega) :
    (rawNatAddF om a b sum cert).realize (rawMem E) v ↔
      (rawMem E (v a) omega ∧ rawMem E (v b) omega ∧ rawMem E (v sum) omega) ∧
        RawNatAddCertificate (rawMem E) (v a) (v b) (v sum) (v cert) (nums 0) (nums 1) (nums 2) := by
  simp only [rawNatAddF,DeltaFormula.realize]
  have h1 : (Fin.snoc v (nums 0) : Fin (n+1)→ℕ) om.castSucc=omega := by
    simpa only [Fin.snoc_castSucc] using hOm
  have h2 : (Fin.snoc (Fin.snoc v (nums 0) : Fin (n+1)→ℕ) (nums 1) : Fin (n+1+1)→ℕ)
      om.castSucc.castSucc=omega := by simpa only [Fin.snoc_castSucc] using hOm
  rw [realize_bindActualNumeralF H ext 0 _ _ _ hOm,realize_bindActualNumeralF H ext 1 _ _ _ h1,
    realize_bindActualNumeralF H ext 2 _ _ _ h2]
  simp only [hOm,realize_rawNatAddAtTagsF,Fin.snoc_castSucc,Fin.snoc_last]

end DeltaFormula

abbrev NatAddFiniteSlots (a b : ℕ) := (Fin 0 × Fin 0) ⊕ (Fin a ⊕ Fin b)

theorem natAddFiniteSlots_card (a b : ℕ) : Fintype.card (NatAddFiniteSlots a b) = a+b := by
  simp only [NatAddFiniteSlots,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Nat.zero_mul,Nat.zero_add]

namespace OmegaStandard

variable {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega : ℕ} (H : OmegaStandard E nums omega)
include H

noncomputable def natAddFiniteSlotsEquiv (a b : ℕ) :
    NatAddFiniteSlots a b ≃ RawSquareLinearSlots (rawMem E) (nums 0) (nums a) (nums b) :=
  ((H.rawNumeralMembersEquiv 0).prodCongr (H.rawNumeralMembersEquiv 0)).sumCongr
    ((H.rawNumeralMembersEquiv a).sumCongr (H.rawNumeralMembersEquiv b))

theorem actual_rawNatAddCertificate_sound
    (ext : ∀ x y,(∀ u,rawMem E u x ↔ rawMem E u y)→x=y) {a b m cert : ℕ}
    (ok : RawNatAddCertificate (rawMem E) (nums a) (nums b) (nums m) cert (nums 0) (nums 1) (nums 2)) :
    m=a+b := by
  obtain ⟨bag,g,_,roster,bij⟩ := ok
  have align := roster.equiv ext (fun h=>Nat.zero_ne_one (H.nat_injective h))
    (fun h=>(by decide : (0 : ℕ) ≠ 2) (H.nat_injective h))
    (fun h=>(by decide : (1 : ℕ) ≠ 2) (H.nat_injective h))
  let e : Fin m ≃ NatAddFiniteSlots a b :=
    (H.rawNumeralMembersEquiv m).trans (bij.equiv.trans
      (align.symm.trans (H.natAddFiniteSlotsEquiv a b).symm))
  simpa only [Fintype.card_fin,natAddFiniteSlots_card] using Fintype.card_congr e

theorem actual_rawNatAddCertificate_exists
    (ext : ∀ x y,(∀ u,rawMem E u x ↔ rawMem E u y)→x=y)
    (pair : ∀ x y,∃ q,ModelsSetPair (rawMem E) q x y)
    (ins : HasInternalInsert (rawMem E)) (a b : ℕ) :
    ∃ cert, RawNatAddCertificate (rawMem E) (nums a) (nums b) (nums (a+b))
      cert (nums 0) (nums 1) (nums 2) := by
  let R := rawMem E
  let slots := H.natAddFiniteSlotsEquiv a b
  have empty (x : ℕ) : ¬R x (nums 0) := fun h=>Bool.false_ne_true ((H.1 x).symm.trans h)
  let : Fintype (RawSquareLinearSlots R (nums 0) (nums a) (nums b)) := Fintype.ofEquiv _ slots
  obtain ⟨bag,roster⟩ := RawSquareLinearRoster.exists_physical
    (s:=nums 0) (a:=nums a) (b:=nums b) (z:=nums 0) (o:=nums 1) (t:=nums 2)
      (nums 0) empty ins pair
  let native := H.rawNumeralMembersEquiv (a+b)
  let finite : NatAddFiniteSlots a b ≃ Fin (a+b) :=
    Fintype.equivFinOfCardEq (natAddFiniteSlots_card a b)
  let toBag := finite.symm.trans (slots.trans
    (roster.equiv ext (fun h=>Nat.zero_ne_one (H.nat_injective h))
      (fun h=>(by decide : (0 : ℕ) ≠ 2) (H.nat_injective h))
      (fun h=>(by decide : (1 : ℕ) ≠ 2) (H.nat_injective h))))
  obtain ⟨g,bij⟩ := RawBijectionOnMembers.exists_of_actual_finite_equiv
    (nums 0) empty ins pair native (native.symm.trans toBag)
  obtain ⟨cert,hcert⟩ := pair bag g
  exact ⟨cert,bag,g,hcert,roster,bij⟩

theorem actual_natAdd_bounded_read_sound
    (ext : ∀ x y,(∀ u,rawMem E u x ↔ rawMem E u y)→x=y)
    {n : ℕ} (om a b sum cert : Fin n) (v : Fin n→ℕ) (hOm : v om=omega)
    (ok : (DeltaFormula.rawNatAddF om a b sum cert).realize (rawMem E) v) :
    ∃ k l, v a=nums k ∧ v b=nums l ∧ v sum=nums (k+l) := by
  obtain ⟨⟨ha,hb,hm⟩,read⟩ := (DeltaFormula.realize_rawNatAddF H ext om a b sum cert v hOm).mp ok
  obtain ⟨k,hk⟩ := (H.2.2 _).mp ha
  obtain ⟨l,hl⟩ := (H.2.2 _).mp hb
  obtain ⟨q,hq⟩ := (H.2.2 _).mp hm
  rw [hk,hl,hq] at read
  exact ⟨k,l,hk,hl,hq.trans (congrArg nums (H.actual_rawNatAddCertificate_sound ext read))⟩

theorem actual_natAdd_bounded_read_exists_at_slots
    (ext : ∀ x y,(∀ u,rawMem E u x ↔ rawMem E u y)→x=y)
    (pair : ∀ x y,∃ q,ModelsSetPair (rawMem E) q x y)
    (ins : HasInternalInsert (rawMem E))
    {n : ℕ} (om a b sum : Fin n) (v : Fin n→ℕ) (hOm : v om=omega)
    (k l : ℕ) (ha : v a=nums k) (hb : v b=nums l) (hm : v sum=nums (k+l)) :
    ∃ cert, (DeltaFormula.rawNatAddF om.castSucc a.castSucc b.castSucc sum.castSucc (Fin.last n)).realize
      (rawMem E) (Fin.snoc v cert) := by
  obtain ⟨cert,read⟩ := H.actual_rawNatAddCertificate_exists ext pair ins k l
  have hOm' : (Fin.snoc v cert : Fin (n+1)→ℕ) om.castSucc=omega := by simpa only [Fin.snoc_castSucc] using hOm
  refine ⟨cert,(DeltaFormula.realize_rawNatAddF H ext _ _ _ _ _ (Fin.snoc v cert) hOm').mpr ?_⟩
  simp only [Fin.snoc_castSucc,Fin.snoc_last,ha,hb,hm]
  exact ⟨⟨(H.2.2 _).mpr ⟨k,rfl⟩,(H.2.2 _).mpr ⟨l,rfl⟩,(H.2.2 _).mpr ⟨k+l,rfl⟩⟩,read⟩

end OmegaStandard
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.OmegaStandard.actual_natAdd_bounded_read_sound
#print axioms InvariantsUniversality.GregoryFragment.OmegaStandard.actual_natAdd_bounded_read_exists_at_slots
