import IUGregoryActualPhysicalFormulaOriginalMarked
import IUGregoryActualPhysicalFormulaSignedOriginal
import IUGregoryActualOriginalWFFormulaRead
import IUGregoryActualOriginalDirectSetCodesSigned
import IUGregoryActualOriginalAddressEqualityTape

open Set Function
open scoped Classical

namespace InvariantsUniversality.GregoryFragment
universe u v
namespace PhysicalHCReading

variable {A : Type u} {E : ℕ→ℕ→Bool} (M : PhysicalHCReading (A:=A) E)
variable (ns : ℕ→A) (hN : ∀ n,M.val (ns n)=HCUniverse.numeral n)

include hN in
/-- The original physical formula has an actual representative in
the exact selected parser row and its genuine original-label descendants.
Duplicated conjunction addresses may change the external enumeration
of the formula, but not its truth under any actual assignment. -/
theorem literalOriginalFormula_reads_selected_row
    {D : RawBank} (wf : WellFounded D.Depends)
    (hD : D.ValidDirectParser E (M.nums ns)
      (M.nums ns 0) (M.nums ns 1) (M.nums ns 2) (M.nums ns 3)) {ω : ℕ}
    (hΩ : OmegaStandard E (M.nums ns) ω) (hPair : ExactRawPairing (rawMem E))
    {n : ℕ} (p : Formula n) {a : A} (hp : M.val a=p.physicalSetCode) :
    D.UsesOnlySymbols (RawBank.OriginalNumeralSymbol (M.nums ns)) n (M.raw a+4) ∧
      ∀ (X : Type v) (I : RelationTape X) (t : Fin n→X),
        ((D.formulaOfWF wf n (M.raw a+4)).recoverPhysicalAddresses (M.nums ns)).realize I t ↔
          p.realize I t := by
  have hType := (M.physicalSetCode_typed_and_truth.{u,v} ns hN p (base:=n) (d:=0) rfl hp).1
  have hMark := M.literalPhysicalCode_originalSymbols ns hN hD p hp
  obtain ⟨r,hCodes,hRead⟩ := TypedDirectSetCode.rawCodes_signed.{v} hType hD
  have hEq : D.formulaOfWF wf n (M.raw a+4)=r :=
    (D.formulaOfWF_codes wf n (M.raw a+4)).read_unique hCodes
  refine ⟨hMark,fun X I t=>?_⟩
  rw [hEq]
  let J := addressEqualityTape (M.nums ns) I
  have literalEq (s : Fin 2→X) : J 2 (M.nums ns 0) s ↔ s 0=s 1 :=
    addressEqualityTape_at _ hΩ.nat_injective I 0 s
  have oldEq : M.originalTape ns J=I := by
    funext k l s
    apply propext
    change J k (M.nums ns (l+1)) s ↔ I k l s
    exact addressEqualityTape_at _ hΩ.nat_injective I (l+1) s
  obtain ⟨_,tags,hn,hb,hnb⟩ := hΩ.literal_syntax_tags hPair
  have read : r.realize J t ↔
      DirectSetTruth (E:=E) (M.nums ns) (M.nums ns 0) (M.nums ns 1)
        (M.nums ns 2) (M.nums ns 3) n J 0 (M.raw a) t true := by
    constructor
    · intro yes
      exact hRead X J t true ⟨fun _=>yes,fun _=>rfl⟩
    · intro tr
      by_contra no
      have f := hRead X J t false ⟨fun e=>False.elim (Bool.false_ne_true e),fun e=>(no e).elim⟩
      exact Bool.false_ne_true (tr.value_unique hΩ tags hn hb hnb false f).symm
  have target : DirectSetTruth (E:=E) (M.nums ns) (M.nums ns 0) (M.nums ns 1)
      (M.nums ns 2) (M.nums ns 3) n J 0 (M.raw a) t true ↔ p.realize I t := by
    have q := M.signed_iff_original_realize ns hN p hp hΩ hPair J literalEq t true
    rw [oldEq] at q
    exact q.trans ⟨fun h=>h.mp rfl,fun hp=>⟨fun _=>hp,fun _=>rfl⟩⟩
  exact (r.realize_recoverPhysicalAddresses I (M.nums ns) t).trans (read.trans target)

end PhysicalHCReading
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.PhysicalHCReading.literalOriginalFormula_reads_selected_row
