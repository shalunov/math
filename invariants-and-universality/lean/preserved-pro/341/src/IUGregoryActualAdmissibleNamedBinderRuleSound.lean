import IUGregoryActualAdmissibleNamedBinderPacket
import IUGregoryActualAdmissibleFreshContextBounded

open Function
universe bindD

namespace InvariantsUniversality.GregoryFragment.AdmissibleHenkin

/-- Every chosen name gives an allowed instance of a real existential.
Consequently a negative existential propagates a negative child at
that exact extended tuple. It does not assume the names are onto. -/
theorem rawNamedBinder_body_positive_implies_parent
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega : ℕ}
    (H : OmegaStandard E nums omega) (B : RawBank) (wf : WellFounded B.Depends)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (ext : ∀ a b,(∀ x,rawMem E x a↔rawMem E x b)→a=b)
    {D : Type bindD} (I : RelationTape D) (names : ℕ→D)
    {parent child name : ℕ}
    (step : RawNamedBinderOccurrence (rawMem E) omega (nums 2) name parent child) :
    B.rawNamedOccurrenceValue (E:=E) (nums:=nums) wf I names child →
      B.rawNamedOccurrenceValue (E:=E) (nums:=nums) wf I names parent := by
  obtain ⟨n,a,root,body,args,old,args',new,t,_,hParent,hArgs,hOld,hBind,hChild,hArgs',hSnoc⟩ :=
    H.rawNamedBinderOccurrence_actual_read ext step
  rw [B.rawNamedOccurrenceValue_of_actual H wf I names (Fin.snoc t a) hChild hArgs'
      (OmegaStandard.namedAssignmentGraph_snoc_exact hOld hSnoc),
    B.rawNamedOccurrenceValue_of_actual H wf I names t hParent hArgs hOld]
  intro childTrue
  have head := (parser.2 n root).2.2.1 body hBind
  have code : B.Codes (root+4) (.existsOne (B.formulaOfWF wf (n+1) (body+4))) :=
    .existsOne head (B.formulaOfWF_codes wf (n+1) (body+4))
  have eq := (B.formulaOfWF_codes wf n (root+4)).read_unique code
  unfold RawBank.markedSelectedFormula
  rw [eq]
  change ∃ x : D,(B.markedSelectedFormula wf nums (n+1) body).realize I
    (Fin.snoc (names ∘ t) x)
  refine ⟨names a,?_⟩
  have snoc : names ∘ Fin.snoc t a=Fin.snoc (names ∘ t) (names a) := by
    funext i
    refine Fin.lastCases ?_ (fun j=>?_) i <;>
      simp only [Function.comp_apply,Fin.snoc_last,Fin.snoc_castSucc]
  exact snoc ▸ childTrue

/-- Soundness of the positive existential step with a literal fresh
name. The new valuation satisfies every original signed row and the
positive body. In particular a closure of the body sequent is used
at the reassigned valuation, not at the original choice of names. -/
theorem rawNamedBinder_fresh_positive_step
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega : ℕ}
    (H : OmegaStandard E nums omega) (B : RawBank) (wf : WellFounded B.Depends)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (ext : ∀ a b,(∀ x,rawMem E x a↔rawMem E x b)→a=b)
    {D : Type bindD} (I : RelationTape D) (names : ℕ→D)
    {ctx yes no row parent child fresh : ℕ} (hSign : yes≠no)
    (step : RawNamedBinderOccurrence (rawMem E) omega (nums 2) (nums fresh) parent child)
    (inCtx : rawMem E row ctx) (hRow : ModelsSetPair (rawMem E) row yes parent)
    (hFresh : RawContextFresh (rawMem E) ctx (nums fresh))
    (hold : ∀ r,rawMem E r ctx→RawSignedRowHolds (rawMem E) yes no
      (B.rawNamedOccurrenceValue (E:=E) (nums:=nums) wf I names) r) :
    ∃ d : D,
      (∀ r,rawMem E r ctx→RawSignedRowHolds (rawMem E) yes no
        (B.rawNamedOccurrenceValue (E:=E) (nums:=nums) wf I (reassignName names fresh d)) r) ∧
      B.rawNamedOccurrenceValue (E:=E) (nums:=nums) wf I (reassignName names fresh d) child := by
  have hT := (rawSignedRowHolds_yes hSign hRow).mp (hold row inCtx)
  obtain ⟨tag,p,hPair,parentFree⟩ := hFresh row inCtx
  have safe := rawOccurrenceAvoidsName_of_fresh ((hPair.components_unique hRow).2 ▸ parentFree)
  obtain ⟨n,a,root,body,args,old,args',new,t,hName,hParent,hArgs,hOld,hBind,hChild,hArgs',hSnoc⟩ :=
    H.rawNamedBinderOccurrence_actual_read ext step
  have eq : fresh=a := H.nat_injective hName
  subst a
  obtain ⟨d,bodyTrue⟩ := rawNamedPositiveExists_reassign_body H B wf parser I names t
    hParent hArgs hOld hBind hChild hArgs' hSnoc (safe n root args old t hParent hArgs hOld) hT
  exact ⟨d,(rawContextFresh_reassign_same_truth B wf I names d hFresh).mpr hold,bodyTrue⟩

end InvariantsUniversality.GregoryFragment.AdmissibleHenkin

#print axioms InvariantsUniversality.GregoryFragment.AdmissibleHenkin.rawNamedBinder_body_positive_implies_parent
#print axioms InvariantsUniversality.GregoryFragment.AdmissibleHenkin.rawNamedBinder_fresh_positive_step
