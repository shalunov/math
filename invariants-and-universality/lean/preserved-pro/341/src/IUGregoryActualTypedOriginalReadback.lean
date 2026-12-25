import IUGregoryOriginalPhysicalLabels
import IUGregoryActualDirectSetTruthValueUniqueness
import IUGregoryActualOriginalDirectSetCodesSigned
import IUGregoryActualOriginalWFFormulaRead

open Set Function
open scoped Classical
universe u

namespace InvariantsUniversality.GregoryFragment

/-- Literal marked codes, rather than arbitrary semantic relations,
carry all of the support information needed for this comparison.
At a conjunction every actual coded child is compared; under a
binder both realizations use the same added value. -/
theorem RawBank.Codes.originalMarked_code_realize_eqOn
    {B : RawBank} {allowed : ℕ→ℕ→Prop} {D : Type u}
    {n i : ℕ} {p : Formula n} (code : B.Codes i p)
    (I J : RelationTape D)
    (agree : ∀ k l, allowed k l → ∀ t : Fin k→D, I k l t ↔ J k l t)
    (marked : B.UsesOnlySymbols allowed n i) (t : Fin n→D) :
    p.realize I t ↔ p.realize J t := by
  revert marked t
  induction code with
  | equal h =>
    intro _ _
    rfl
  | @relation n k i l a head =>
    intro marked t
    exact agree k l (marked.root head) (t ∘ a)
  | @neg n i j p head child ih =>
    intro marked t
    have edge : B.Depends (n,j) (n,i) := by simp [RawBank.Depends,head]
    exact not_congr (ih (marked.below edge) t)
  | @conjunction n i ps head children ih =>
    intro marked t
    refine forall_congr' (fun j=>?_ )
    have edge : B.Depends (n,B.conjunct n i j) (n,i) := by
      simpa only [RawBank.Depends,head] using
        (show ∃ k,(n,B.conjunct n i j)=(n,B.conjunct n i k) from ⟨j,rfl⟩)
    exact ih j (marked.below edge) t
  | @existsOne n i j p head child ih =>
    intro marked t
    have edge : B.Depends (n+1,j) (n,i) := by simp [RawBank.Depends,head]
    exact exists_congr (fun v=>ih (marked.below edge) (Fin.snoc t v))

/-- Compare signed readings by their same actual marked parser code.
This uses the existing uniqueness theorem at the physical root;
neither the tapes nor their assignment are readdressed. -/
theorem RawBank.marked_typed_truth_congr
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {ω atom neg binder unary all : ℕ}
    {B : RawBank} (parser : B.ValidDirectParser E nums atom neg binder all)
    (H : OmegaStandard E nums ω) (T : DirectSyntaxTags (rawMem E) atom unary all)
    (hn : rawMem E neg unary) (hb : rawMem E binder unary) (hnb : neg≠binder)
    (allowed : ℕ→ℕ→Prop) {D : Type u} (I J : RelationTape D)
    (agree : ∀ k l, allowed k l → ∀ t : Fin k→D, I k l t ↔ J k l t)
    {base d p : ℕ} (typed : TypedDirectSetCode (E:=E) nums atom neg binder all base d p)
    (marked : B.UsesOnlySymbols allowed (base+d) (p+4)) (t : Fin (base+d)→D) :
    DirectSetTruth (E:=E) nums atom neg binder all base I d p t true ↔
      DirectSetTruth (E:=E) nums atom neg binder all base J d p t true := by
  obtain ⟨f,code,signed⟩ := typed.rawCodes_signed.{u} parser
  have read (V : RelationTape D) :
      DirectSetTruth (E:=E) nums atom neg binder all base V d p t true ↔
        f.realize V t := by
    constructor
    · intro yes
      by_contra notTrue
      have no := signed D V t false
        ⟨fun impossible=>False.elim (Bool.false_ne_true impossible),
          fun seen=>(notTrue seen).elim⟩
      exact Bool.false_ne_true (yes.value_unique H T hn hb hnb false no).symm
    · intro yes
      exact signed D V t true ⟨fun _=>yes,fun _=>rfl⟩
  exact (read I).trans
    ((code.originalMarked_code_realize_eqOn I J agree marked t).trans (read J).symm)

def originalAddressTape {D : Type u} (nums : ℕ→ℕ) (I : RelationTape D) : RelationTape D :=
  fun k l t=>I k (nums (l+1)) t

/-- A generic typed original-marked raw root, not necessarily the exact
physicalSetCode of any preselected external Formula, has true signed
read on arbitrary raw tape exactly when its chosen recovered parser
row is true on the original tape. Repeated rows in an external
countable enumeration of a set conjunction are harmless. -/
theorem RawBank.originalMarkedParserRow_true_iff
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {ω unary base d p : ℕ}
    (B : RawBank) (wf : WellFounded B.Depends)
    (H : OmegaStandard E nums ω)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (T : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
    (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary) (hnb : nums 1≠nums 2)
    (typed : TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) base d p)
    (marked : B.UsesOnlySymbols (RawBank.OriginalNumeralSymbol nums) (base+d) (p+4))
    {D : Type u} (I : RelationTape D) (identity : ∀ v : Fin 2→D, I 2 (nums 0) v ↔ v 0=v 1)
    (t : Fin (base+d)→D) :
    DirectSetTruth (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) base I d p t true ↔
      ((B.formulaOfWF wf (base+d) (p+4)).recoverPhysicalAddresses nums).realize
        (originalAddressTape nums I) t := by
  let U := originalAddressTape nums I
  let J := addressEqualityTape nums U
  have agreement (k l : ℕ) (legal : RawBank.OriginalNumeralSymbol nums k l) (s : Fin k→D) :
      I k l s ↔ J k l s := by
    rcases legal with ⟨a,ha⟩|⟨e,kTwo⟩
    · subst l
      exact (addressEqualityTape_at nums H.nat_injective U (a+1) s).symm
    · subst k
      subst l
      exact (identity s).trans (addressEqualityTape_at nums H.nat_injective U 0 s).symm
  have same := RawBank.marked_typed_truth_congr parser H T hn hb hnb
    (RawBank.OriginalNumeralSymbol nums) I J agreement typed marked t
  obtain ⟨r,codes,signed⟩ := typed.rawCodes_signed.{u} parser
  have eq : B.formulaOfWF wf (base+d) (p+4)=r :=
    (B.formulaOfWF_codes wf (base+d) (p+4)).read_unique codes
  have read :
      DirectSetTruth (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) base J d p t true ↔
      r.realize J t := by
    constructor
    · intro truth
      by_contra hfalse
      have falseRow := signed D J t false
        ⟨fun e=>False.elim (Bool.false_ne_true e),fun yes=>(hfalse yes).elim⟩
      exact Bool.false_ne_true (truth.value_unique H T hn hb hnb false falseRow).symm
    · intro truth
      exact signed D J t true ⟨fun _=>truth,fun _=>rfl⟩
  rw [eq]
  exact same.trans (read.trans (r.realize_recoverPhysicalAddresses U nums t).symm)

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.RawBank.originalMarkedParserRow_true_iff

#print axioms InvariantsUniversality.GregoryFragment.RawBank.Codes.originalMarked_code_realize_eqOn
