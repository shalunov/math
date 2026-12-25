import IUGregoryActualOneHotWitnessWire
import IUGregoryActualEnumerationReadTop
import IUGregoryActualPairedBooleanNames
import IUGregoryAnalyticCommitments

namespace InvariantsUniversality.GregoryCollapse
open Set Function
open InvariantsUniversality.GregoryFragment InvariantsUniversality.HomogeneousHost
open InvariantsUniversality.OpenJoining1042.RawGuard
open InvariantsUniversality.OpenJoining1042.OneHot
open scoped Classical

universe nameU nameI
namespace NamedClosedWitness
variable {B : Type nameU} [CompleteBooleanAlgebra B]

structure DigitPartition (B : Type nameU) [CompleteBooleanAlgebra B] where
  digit : ℕ→ℕ→B
  total : ∀ i,(⨆ k,digit i k)=⊤
  unique : ∀ i k l,k≠l→Disjoint (digit i k) (digit i l)

def probe (V : ℕ→ℕ→B) (W : DigitPartition B) (b : ForbiddenCylinder) : B :=
  (⨅ i : Fin b.width,⨅ j : Fin b.width,if b.bits i j then V i.val j.val else (V i.val j.val)ᶜ)⊓
    (⨅ i : Fin b.width,W.digit i.val (b.digits i))

def joinedWitnessName (V : ℕ→ℕ→B) (W : DigitPartition B) :
    ℕ→ℕ→B :=
  fun i k=>if i%2=0 then V (i/2) k else W.digit (i/2) k

@[simp] theorem joinedWitnessName_even (V : ℕ→ℕ→B) (W : DigitPartition B) (i k : ℕ) :
    joinedWitnessName V W (2*i) k=V i k := by
  have e : 2*i%2=0 := by omega
  have d : (2*i)/2=i := by omega
  simp [joinedWitnessName,e,d]

@[simp] theorem joinedWitnessName_odd (V : ℕ→ℕ→B) (W : DigitPartition B) (i k : ℕ) :
    joinedWitnessName V W (2*i+1) k=W.digit i k := by
  have d : (2*i+1)/2=i := by omega
  simp [joinedWitnessName,d]

private theorem yes_iInf_finite {B : Type nameU} [CompleteBooleanAlgebra B]
    (R : BooleanRead B) {I : Type nameI} [Finite I] (f : I→B)
    (h : ∀ i,f i∈R.yes) : (⨅ i,f i)∈R.yes := by
  have cl : InfClosed R.yes := fun _ ha _ hb=>R.meet ha hb
  exact cl.iInf_mem R.one h

/-- Literal row/digit Bool coordinates are paired into the existing
§10.4.2 witness decoder, not a second natural-number read. -/
def joinedWitnessBits (x : ValueList) : Bits :=
  fun n=>x (Nat.unpair n).1 (Nat.unpair n).2

noncomputable def decodeJoinedWitness (x : ValueList) : Baire := oneHotOut (joinedWitnessBits x)

theorem decodeJoinedWitness_exact (x : ValueList) (i k : ℕ)
    (mark : x i k=true) (uniq : ∀ l,x i l=true→l=k) :
    decodeJoinedWitness x i=k := by
  have mk : HasMark i (joinedWitnessBits x) := ⟨k,by simpa [joinedWitnessBits] using mark⟩
  have conflict (l m : ℕ) : NoConflict i l m (joinedWitnessBits x) := by
    intro ltrue mtrue
    have a := uniq l (by simpa [joinedWitnessBits] using ltrue)
    have b := uniq m (by simpa [joinedWitnessBits] using mtrue)
    exact a.trans b.symm
  exact oneHotOut_mark mk conflict (by simpa [joinedWitnessBits] using mark)

/-- Use the already checked complete Boolean Borel interpretation:
the named witness is a genuine one-hot real and satisfies the
specified literal closed graph, with the original ground bit tape. -/
theorem joinedWitness_codeTop_of_safe (V : ℕ→ℕ→B) (W : DigitPartition B)
    (S : Set (ValueList×Baire)) (F : Set ForbiddenCylinder) (c : EnumerationTest)
    (exactBank : ∀ x w,AvoidsForbidden F x w↔(x,w)∈S)
    (readCode : ∀ q,(c.eval q) ↔ (evenRead q,decodeJoinedWitness (oddRead q))∈S)
    (safe : ∀ b∈F,probe V W b=⊥) :
    enumerationBooleanValue (joinedWitnessName V W) c=⊤ := by
  let digitCover (i : ℕ) : Set B := range (W.digit i)
  let bitCover (i j : ℕ) : Set B := {V i j,(V i j)ᶜ}
  let bank : Set (Set B) := range digitCover ∪ range (fun p : ℕ×ℕ=>bitCover p.1 p.2)
  have hc : bank.Countable := (countable_range _).union (countable_range _)
  have top (U : Set B) (hU : U∈bank) : sSup U=⊤ := by
    rcases hU with ⟨i,rfl⟩|⟨p,rfl⟩
    · change sSup (range (W.digit i))=⊤
      rw [sSup_range,W.total i]
    · change sSup ({V p.1 p.2,(V p.1 p.2)ᶜ} : Set B)=⊤
      rw [sSup_insert,sSup_singleton,sup_compl_eq_top]
  refine enumerationBooleanValue_top_of_reads (joinedWitnessName V W) c bank hc top ?_
  intro R hit
  apply (readCode _).mpr
  let q : ValueList := booleanReadEnumeration R (joinedWitnessName V W)
  have rdDigit (i k : ℕ) : oddRead q i k=true ↔ W.digit i k∈R.yes := by
    change decide (joinedWitnessName V W (2*i+1) k∈R.yes)=true ↔ _
    rw [joinedWitnessName_odd,decide_eq_true_eq]
  have rdBit (i k : ℕ) :
      evenRead q i k=true ↔ V i k∈R.yes := by
    change decide (joinedWitnessName V W (2*i) k∈R.yes)=true ↔ _
    rw [joinedWitnessName_even,decide_eq_true_eq]
  have one : ∀ i,∃! k,oddRead q i k=true := by
    intro i
    obtain ⟨_,⟨k,rfl⟩,hk⟩ := hit (digitCover i) (Or.inl ⟨i,rfl⟩)
    refine ⟨k,(rdDigit i k).mpr hk,?_⟩
    intro l hl
    by_contra ne
    have e := (disjoint_iff.mp (W.unique i l k ne))
    exact R.zero (e ▸ R.meet ((rdDigit i l).mp hl) hk)
  apply (exactBank _ _).mp
  intro b hb h
  have hBits (i j : Fin b.width) :
      (if b.bits i j then V i.val j.val else (V i.val j.val)ᶜ)∈R.yes := by
    have eq := h.1 i j
    cases e : b.bits i j
    · have no : V i.val j.val∉R.yes := by
        intro yes
        exact Bool.false_ne_true ((eq.trans e).symm.trans ((rdBit i.val j.val).mpr yes))
      have cover := hit (bitCover i.val j.val) (Or.inr ⟨(i.val,j.val),rfl⟩)
      simpa [e] using (BooleanRead.decision_of_partition cover).mpr no
    · simpa [e] using (rdBit i.val j.val).mp (eq.trans e)
  have hDigits (i : Fin b.width) : W.digit i.val (b.digits i)∈R.yes := by
    apply (rdDigit i.val _).mp
    obtain ⟨k,hk,unique⟩ := one i.val
    have eq := decodeJoinedWitness_exact (oddRead q) i.val k hk unique
    have digit : b.digits i=k := (h.2 i).symm.trans eq
    simpa only [digit] using hk
  have meet := R.meet (yes_iInf_finite R _ (fun i=>yes_iInf_finite R _ (hBits i)))
      (yes_iInf_finite R _ hDigits)
  change probe V W b∈R.yes at meet
  exact R.zero (safe b hb ▸ meet)


theorem witnessProbe_bot_of_joined_codeTop (V : ℕ→ℕ→B) (W : DigitPartition B)
    (S : Set (ValueList×Baire)) (c : EnumerationTest)
    (readCode : ∀ q,(c.eval q) ↔ (evenRead q,decodeJoinedWitness (oddRead q))∈S)
    (hTop : enumerationBooleanValue (joinedWitnessName V W) c=⊤)
    (b : ForbiddenCylinder) (forbidden : ∀ q w,b.matches q w→(q,w)∉S) :
    probe V W b=⊥ := by
  by_contra ne
  let joined := joinedWitnessName V W
  obtain ⟨R,hProbe,hBank⟩ := exists_booleanRead_respecting
    (enumerationBooleanCovers_countable joined c) (fun _=>enumerationBooleanCovers_top joined c) ne
  let q := booleanReadEnumeration R joined
  have hS : (evenRead q,decodeJoinedWitness (oddRead q))∈S := by
    have hc : c.eval q := (enumerationBoolean_read joined c R hBank).mp (hTop.symm ▸ R.one)
    exact (readCode q).mp hc
  have rdDigit (i k : ℕ) : oddRead q i k=true ↔ W.digit i k∈R.yes := by
    change decide (joinedWitnessName V W (2*i+1) k∈R.yes)=true ↔ _
    rw [joinedWitnessName_odd,decide_eq_true_eq]
  have rdBit (i k : ℕ) :
      evenRead q i k=true ↔ V i k∈R.yes := by
    change decide (joinedWitnessName V W (2*i) k∈R.yes)=true ↔ _
    rw [joinedWitnessName_even,decide_eq_true_eq]
  apply forbidden _ _ ?_ hS
  constructor
  · intro i j
    have hp : (if b.bits i j then V i.val j.val else (V i.val j.val)ᶜ)∈R.yes :=
      R.up hProbe (inf_le_left.trans ((iInf_le _ i).trans (iInf_le _ j)))
    cases e : b.bits i j
    · have minus : (V i.val j.val)ᶜ∈R.yes := by simpa [e] using hp
      cases hRead : evenRead q i.val j.val
      · rfl
      · exact (R.not_compl ((rdBit i.val j.val).mp hRead) minus).elim
    · exact (rdBit i.val j.val).mpr (by simpa [e] using hp)
  · intro i
    have mark : W.digit i.val (b.digits i)∈R.yes :=
      R.up hProbe (inf_le_right.trans (iInf_le _ i))
    have uniq (l : ℕ) (hl : oddRead q i.val l=true) : l=b.digits i := by
      by_contra h
      have d := (disjoint_iff.mp (W.unique i.val l (b.digits i) h))
      exact R.zero (d ▸ R.meet ((rdDigit i.val l).mp hl) mark)
    exact decodeJoinedWitness_exact (oddRead q) i.val (b.digits i)
      ((rdDigit i.val _).mpr mark) uniq

theorem joinedWitness_exact_codeTop_iff_probes (V : ℕ→ℕ→B) (W : DigitPartition B)
    (S : Set (ValueList×Baire)) (F : Set ForbiddenCylinder) (c : EnumerationTest)
    (exactBank : ∀ x w,AvoidsForbidden F x w↔(x,w)∈S)
    (readCode : ∀ q,(c.eval q) ↔ (evenRead q,decodeJoinedWitness (oddRead q))∈S) :
    enumerationBooleanValue (joinedWitnessName V W) c=⊤ ↔
      ∀ b∈F,probe V W b=⊥ := by
  constructor
  · intro h b hb
    exact witnessProbe_bot_of_joined_codeTop V W S c readCode h b
      (fun q w yes hS=>(exactBank q w).mpr hS b hb yes)
  · exact joinedWitness_codeTop_of_safe V W S F c exactBank readCode

end NamedClosedWitness
end InvariantsUniversality.GregoryCollapse
