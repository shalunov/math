import IUGregoryActualPhysicalFormulaTypedAndTruth
import IUGregoryActualDirectSetTruthValueUniqueness
import IUGregoryActualOriginalLiteralSyntaxTags

namespace InvariantsUniversality.GregoryFragment
open Set Function
open scoped Classical

universe u v
namespace PhysicalHCReading
variable {A : Type u} {E : ℕ→ℕ→Bool} (M : PhysicalHCReading (A:=A) E)
variable (ns : ℕ→A) (hN : ∀ n, M.val (ns n)=HCUniverse.numeral n)

include hN in
/-- The literal physical σ code in the accessible part has exactly its
original semantics in any actual model carrier. In particular this does
not need a Nat Tarski table, a global raw-parser WF assumption, or
countability of the external carrier. -/
theorem signed_iff_original_realize {n : ℕ} (p : Formula n) {i : A}
    (hv : M.val i=p.physicalSetCode) {ω : ℕ}
    (hΩ : OmegaStandard E (M.nums ns) ω) (hPair : ExactRawPairing (rawMem E))
    {X : Type v} (I : RelationTape X)
    (hEq : ∀ t : Fin 2→X, I 2 (M.nums ns 0) t ↔ t 0=t 1)
    (t : Fin n→X) (b : Bool) :
    DirectSetTruth (E:=E) (M.nums ns) (M.nums ns 0) (M.nums ns 1)
      (M.nums ns 2) (M.nums ns 3) n I 0 (M.raw i) t b ↔
      (b=true ↔ p.realize (M.originalTape ns I) t) := by
  obtain ⟨_,physical⟩ := M.physicalSetCode_typed_and_truth ns hN p
    (base:=n) (d:=0) rfl hv
  have read (c : Bool) (hc : c=true ↔ p.realize (M.originalTape ns I) t) :=
    physical I hEq t c (by simpa [Function.comp_apply] using hc)
  constructor
  · intro ht
    let c := decide (p.realize (M.originalTape ns I) t)
    have hc : c=true ↔ p.realize (M.originalTape ns I) t := ⟨of_decide_eq_true,decide_eq_true⟩
    obtain ⟨_,tags,hn,hb,hnb⟩ := hΩ.literal_syntax_tags hPair
    have eq := ht.value_unique hΩ tags hn hb hnb c (read c hc)
    exact eq.symm ▸ hc
  · exact read b

include hN in
/-- A true physical root in the actual Γ carrier satisfies exactly the
original manuscript sentence under the re-read original symbols. -/
theorem originalSentence_of_truePhysicalRoot (p : Formula 0) {i : A}
    (hv : M.val i=p.physicalSetCode) {ω : ℕ}
    (hΩ : OmegaStandard E (M.nums ns) ω) (hPair : ExactRawPairing (rawMem E))
    {X : Type v} (I : RelationTape X)
    (hEq : ∀ t : Fin 2→X, I 2 (M.nums ns 0) t ↔ t 0=t 1)
    (ht : DirectSetTruth (E:=E) (M.nums ns) (M.nums ns 0) (M.nums ns 1)
      (M.nums ns 2) (M.nums ns 3) 0 I 0 (M.raw i) Fin.elim0 true) :
    RawSatisfies (M.originalTape ns I) p :=
  ((M.signed_iff_original_realize ns hN p hv hΩ hPair I hEq Fin.elim0 true).mp ht).mp rfl

end PhysicalHCReading

end InvariantsUniversality.GregoryFragment
