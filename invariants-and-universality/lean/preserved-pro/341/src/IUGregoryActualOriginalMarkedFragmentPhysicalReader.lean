import IUGregoryActualFinitePairGraphAxiomReaders
import IUGregoryActualTypedOriginalReadback
import IUGregoryActualCanonicalFormulaRepresentatives
import IUGregoryActualNativeTypedMarkCore

open Set Function
open scoped Classical
universe u
namespace InvariantsUniversality.GregoryFragment

namespace RawBank

def originalSupportOne (n : ℕ) : Formula n :=
  (Formula.equal (0:Fin (n+1)) 0).neg.existsOne

def originalSupportThree : (n : ℕ)→Formula n
  | 0 => (originalSupportOne 0).neg
  | _+1 => .equal 0 0

theorem HasTrueSupport.codes_one {D : RawBank} (h : D.HasTrueSupport) (n : ℕ) :
    D.Codes 1 (originalSupportOne n) :=
  .existsOne (h n (1:Fin 4)) (.neg (h (n+1) (2:Fin 4)) (.equal (h (n+1) (3:Fin 4))))

theorem HasTrueSupport.codes_three {D : RawBank} (h : D.HasTrueSupport) (n : ℕ) :
    D.Codes 3 (originalSupportThree n) := by
  cases n with
  | zero => exact .neg (h 0 (3:Fin 4)) (h.codes_one 0)
  | succ n => exact .equal (h (n+1) (3:Fin 4))

theorem HasTrueSupport.codes_two {D : RawBank} (h : D.HasTrueSupport) (n : ℕ) :
    D.Codes 2 (originalSupportThree n).neg :=
  .neg (h n (2:Fin 4)) (h.codes_three n)

theorem HasTrueSupport.codes_zero {D : RawBank} (h : D.HasTrueSupport) (n : ℕ) :
    D.Codes 0 (originalSupportOne n).neg :=
  .neg (h n (0:Fin 4)) (h.codes_one n)

end RawBank

namespace ActualMarkedFormulaRead

variable {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {omega unary : ℕ}
variable (H : OmegaStandard E nums omega) (wf : WellFounded B.Depends)
variable (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
variable (tags : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
variable (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary) (hnb : nums 1≠nums 2)
variable (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b) (ins : HasInternalInsert (rawMem E))

include H parser tags hn hb hnb pair ins in
/-- The four external canonical reader support slots are not all
raw formula addresses. Each gets its own genuine pure-equality
physical read, not a fictitious typed address of the form i-4. -/
theorem actual_read_support_slot (n i : ℕ) (small : i<4) :
    Nonempty (ActualMarkedFormulaRead.{u} (E:=E) nums B
      ((B.formulaOfWF wf n i).recoverPhysicalAddresses nums)) := by
  have one (m : ℕ) : Nonempty (ActualMarkedFormulaRead.{u} (E:=E) nums B (RawBank.originalSupportOne m)) := by
    obtain ⟨eq⟩ := actual_equality_read H parser tags hn hb hnb pair ins (0:Fin (m+1)) 0
    obtain ⟨bad⟩ := wrapActualNeg H parser tags hn hb hnb pair eq
    exact wrapActualExists H parser tags hn hb hnb pair bad
  have three (m : ℕ) : Nonempty (ActualMarkedFormulaRead.{u} (E:=E) nums B (RawBank.originalSupportThree m)) := by
    cases m with
    | zero =>
      obtain ⟨a⟩ := one 0
      exact wrapActualNeg H parser tags hn hb hnb pair a
    | succ k => exact actual_equality_read H parser tags hn hb hnb pair ins (0:Fin (k+1)) 0
  have split : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases split with rfl|rfl|rfl|rfl
  · rw [(B.formulaOfWF_codes wf n 0).read_unique (parser.1.codes_zero n)]
    obtain ⟨a⟩ := one n
    exact wrapActualNeg H parser tags hn hb hnb pair a
  · rw [(B.formulaOfWF_codes wf n 1).read_unique (parser.1.codes_one n)]
    exact one n
  · rw [(B.formulaOfWF_codes wf n 2).read_unique (parser.1.codes_two n)]
    cases n with
    | zero =>
      obtain ⟨a⟩ := three 0
      exact wrapActualNeg H parser tags hn hb hnb pair a
    | succ k =>
      obtain ⟨a⟩ := three (k+1)
      exact wrapActualNeg H parser tags hn hb hnb pair a
  · rw [(B.formulaOfWF_codes wf n 3).read_unique (parser.1.codes_three n)]
    cases n with
    | zero => exact three 0
    | succ k => exact three (k+1)

include tags hn hb hnb pair ins in
/-- Every formula of the actual marked fragment has a genuine
physical read. Non-support rows use their exact source address
and the existing arbitrary-carrier signed parser readback. -/
theorem of_actual_original_member {n : ℕ} {p : Formula n}
    (member : p∈(RawBank.originalMarkedSubformulaFragment wf parser H.nat_injective).formulas n) :
    Nonempty (ActualMarkedFormulaRead.{u} (E:=E) nums B p) := by
  obtain ⟨raw,⟨i,⟨hTyped,hMarked⟩,rfl⟩,rfl⟩ := member
  rcases hTyped with small|⟨base,depth,root,rfl,rfl,typed⟩
  · exact actual_read_support_slot H wf parser tags hn hb hnb pair ins n i small
  · have atDepthZero : TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) (base+depth) 0 root :=
      typed.rebase_total_width (Nat.add_zero (base+depth)).symm
    refine ⟨⟨root,atDepthZero,hMarked,?_⟩⟩
    intro D I eq t
    exact B.originalMarkedParserRow_true_iff wf H parser tags hn hb hnb atDepthZero hMarked I eq t

include tags hn hb hnb in
/-- A genuine marked root supplies an exact representative of the
given meaning in the actual fragment. We do not identify two
different enumerations of the same actual child set syntactically. -/
theorem canonical_representative_of_read {n : ℕ} {p : Formula n}
    (A : ActualMarkedFormulaRead.{u} (E:=E) nums B p) :
    ∃ q∈(RawBank.originalMarkedSubformulaFragment wf parser H.nat_injective).formulas n,
      ∀ (D : Type u) (I : RelationTape D) (t : Fin n→D),q.realize I t ↔ p.realize I t := by
  let q := B.markedSelectedFormula wf nums n A.root
  have inFragment : q∈(RawBank.originalMarkedSubformulaFragment wf parser H.nat_injective).formulas n :=
    RawBank.originalMarkedSubformulaFragment_contains_selected wf parser H.nat_injective A.typed A.marked
  refine ⟨q,inFragment,?_⟩
  intro D I t
  let raw := addressEqualityTape nums I
  have id : ∀ s : Fin 2→D,raw 2 (nums 0) s ↔ s 0=s 1 :=
    fun s=>addressEqualityTape_at nums H.nat_injective I 0 s
  have unaddress : originalAddressTape nums raw=I := by
    funext k l s
    exact propext (addressEqualityTape_at nums H.nat_injective I (l+1) s)
  have source := B.originalMarkedParserRow_true_iff wf H parser tags hn hb hnb A.typed A.marked raw id t
  have target := A.truth D raw id t
  change _ ↔ p.realize (originalAddressTape nums raw) t at target
  rw [unaddress] at source target
  exact source.symm.trans target

end ActualMarkedFormulaRead
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.ActualMarkedFormulaRead.of_actual_original_member
