import IUGregoryActualDirectFalseTapeAtomicVerdict
import IUGregoryActualDirectFalseTapeInstruction
import IUGregoryActualTypedOriginalReadback

open Set Function
open scoped Classical
universe u v
namespace InvariantsUniversality.GregoryFragment

noncomputable abbrev ActualFalsePhysicalTape (nums : ℕ→ℕ) :=
  addressEqualityTape nums (falseOriginalTape ℕ)

def ActualCodeValuation {E : ℕ→ℕ→Bool} (nums : ℕ→ℕ)
    {n : ℕ} (t : Fin n→ℕ) (env : ℕ) : Prop :=
  (∀ i,t i<n) ∧
  ModelsIndexGraph (rawMem E) (fun i : Fin n=>nums i) (fun i=>nums (t i)) env

theorem ActualCodeValuation.extend {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ}
    {n env env' a : ℕ} {t : Fin n→ℕ}
    (h : ActualCodeValuation (E:=E) nums t env) (ha : a<n+1)
    (step : RawTupleSnoc (rawMem E) env (nums n) (nums a) env') :
    ActualCodeValuation (E:=E) nums (Fin.snoc t a) env' := by
  refine ⟨?_,step.numeral_index_graph h.2⟩
  intro i
  refine Fin.lastCases ?_ (fun j=>?_) i
  · simpa only [Fin.snoc_last] using ha
  · simpa only [Fin.snoc_castSucc] using Nat.lt_trans (h.1 j) (Nat.lt_succ_self n)

theorem bounded_last_profile {n : ℕ} {t : Fin n→ℕ}
    (bounded : ∀ i,t i<n) (a : ℕ) :
    ∃ b,b<n+1 ∧ SameEqualityProfile (Fin.snoc t a) (Fin.snoc t b) := by
  have self : SameEqualityProfile t t := fun _ _=>Iff.rfl
  by_cases old : ∃ i,t i=a
  · obtain ⟨i,hi⟩ := old
    exact ⟨t i,Nat.lt_trans (bounded i) (Nat.lt_succ_self n),self.snoc (fun j=>by rw [hi])⟩
  · refine ⟨n,Nat.lt_succ_self _,self.snoc ?_⟩
    intro i
    exact ⟨fun e=>(old ⟨i,e⟩).elim,fun e=>(Nat.ne_of_lt (bounded i) e).elim⟩

theorem originalAddressTape_false_original {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega : ℕ}
    (H : OmegaStandard E nums omega) (Y : Type u) :
    originalAddressTape nums (addressEqualityTape nums (falseOriginalTape Y)) = falseOriginalTape Y := by
  funext k l t
  exact propext (addressEqualityTape_at nums H.nat_injective (falseOriginalTape Y) (l+1) t)

theorem RawBank.actual_false_tape_marked_assignment_profile
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {unary omega base d p : ℕ}
    {B : RawBank} (H : OmegaStandard E nums omega) (wf : WellFounded B.Depends)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (tags : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
    (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary) (hnb : nums 1≠nums 2)
    (typed : TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) base d p)
    (mark : B.UsesOnlySymbols (RawBank.OriginalNumeralSymbol nums) (base+d) (p+4))
    {D : Type u} {X : Type v} [Infinite D] [Infinite X]
    (a : Fin (base+d)→D) (b : Fin (base+d)→X) (same : SameEqualityProfile a b) :
    OriginalPhysicalTrue (E:=E) nums base (addressEqualityTape nums (falseOriginalTape D)) d p a ↔
      OriginalPhysicalTrue (E:=E) nums base (addressEqualityTape nums (falseOriginalTape X)) d p b := by
  have ha := B.originalMarkedParserRow_true_iff wf H parser tags hn hb hnb typed mark
    (addressEqualityTape nums (falseOriginalTape D))
    (fun s=>addressEqualityTape_at nums H.nat_injective (falseOriginalTape D) 0 s) a
  have hb' := B.originalMarkedParserRow_true_iff wf H parser tags hn hb hnb typed mark
    (addressEqualityTape nums (falseOriginalTape X))
    (fun s=>addressEqualityTape_at nums H.nat_injective (falseOriginalTape X) 0 s) b
  rw [originalAddressTape_false_original H D] at ha
  rw [originalAddressTape_false_original H X] at hb'
  have compare := ((B.formulaOfWF wf (base+d) (p+4)).recoverPhysicalAddresses nums).realize_false_original_tape_profile a b same
  exact ha.trans (compare.trans hb'.symm)

theorem RawBank.actual_false_tape_binder_finite_profile {E : ℕ→ℕ→Bool}
    {nums : ℕ→ℕ} {unary omega base d p child : ℕ} {B : RawBank}
    (H : OmegaStandard E nums omega) (wf : WellFounded B.Depends)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (tags : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
    (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary) (hnb : nums 1≠nums 2)
    (shape : ModelsSetPair (rawMem E) p (nums 2) child)
    (typed : TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) base (d+1) child)
    (mark : B.UsesOnlySymbols (RawBank.OriginalNumeralSymbol nums) (base+(d+1)) (child+4))
    (t : Fin (base+d)→ℕ) (pre : ∀ i,t i<base+d) :
    OriginalPhysicalTrue (E:=E) nums base (ActualFalsePhysicalTape nums) d p t ↔
      ∃ v,v<base+d+1 ∧ OriginalPhysicalTrue (E:=E) nums base
        (ActualFalsePhysicalTape nums) (d+1) child (Fin.snoc t v) := by
  rw [OriginalPhysicalTrue.binder_exact H parser tags hn hb hnb shape typed (ActualFalsePhysicalTape nums) t]
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨b,hbnd,same⟩ := bounded_last_profile pre a
    exact ⟨b,hbnd,(B.actual_false_tape_marked_assignment_profile H wf parser tags hn hb hnb
      typed mark (Fin.snoc t a) (Fin.snoc t b) same).mp ha⟩
  · rintro ⟨b,_,hb'⟩
    exact ⟨b,hb'⟩

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.RawBank.actual_false_tape_marked_assignment_profile
#print axioms InvariantsUniversality.GregoryFragment.RawBank.actual_false_tape_binder_finite_profile
