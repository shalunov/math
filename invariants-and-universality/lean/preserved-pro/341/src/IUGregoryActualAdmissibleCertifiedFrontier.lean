import IUGregoryActualAdmissibleAtomicClashFormation
import IUGregoryActualAdmissibleCertifiedFiniteGraft
import IUGregoryActualAdmissibleFiniteFrontierPhysical

namespace InvariantsUniversality.GregoryFragment.AdmissibleHenkin

/-- External finite consistency means absence of an actual proof
certificate for its physically formed finite context. It is not
defined to be semantic satisfiability. -/
def CertifiedRawFrontier {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {yes no : ℕ}
    (C : NamedRawFrontierCodec E nums yes no) (rule : ℕ→ℕ→ℕ→Prop)
    (s : Finset SignedRawSite) : Prop :=
  ∃ context proof,RawFiniteFrontier (E:=E) C.row s context ∧
    RawProofCertificate (rawMem E) rule context proof

theorem actual_certifiedFrontier_from_atomic_matrix
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega yes no : ℕ}
    (H : OmegaStandard E nums omega) (C : NamedRawFrontierCodec E nums yes no)
    (ext : ∀ a b,(∀ z,rawMem E z a↔rawMem E z b)→a=b)
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b)
    (ins : HasInternalInsert (rawMem E)) (union : HasInternalUnion (rawMem E))
    (rule : ℕ→ℕ→ℕ→Prop)
    (acceptAtom : ∀ ctx cert children,
      (DeltaFormula.rawAtomicClashCertificateF (n:=8) 0 1 2 3 4 5 6 7).realize
        (rawMem E) ![omega,nums 0,nums 1,nums 2,yes,no,ctx,cert] →
      rule ctx cert children)
    {s : Finset SignedRawSite} {ctx : ℕ}
    (hCtx : RawFiniteFrontier (E:=E) C.row s ctx)
    (matrix : (∃ len width roster bank x y negative,
      RawEqualityPathClash (rawMem E) omega (nums 0) (nums 1) (nums 2) yes no ctx
        len width roster bank x y negative) ∨
      ∃ label arity row row' input input' val val' bank,
        RawOrdinaryAtomicClash (rawMem E) omega (nums 0) (nums 1) (nums 2) yes no ctx
          label arity row row' input input' val val' bank) :
    CertifiedRawFrontier C rule s := by
  obtain ⟨cert,checked⟩ := actual_rawAtomicClashCertificate_exists H ext pair ins matrix
  let R := rawMem E
  have empty : ∀ x,¬R x (nums 0) := fun x h=>Bool.false_ne_true ((H.1 x).symm.trans h)
  obtain ⟨proof,proved⟩ := actual_certified_graft R pair ins union
    (pool:=nums 0) (acceptAtom ctx cert (nums 0) checked)
    (fun e he=>(empty e he).elim) (fun j hj=>(empty j hj).elim)
  exact ⟨ctx,proof,hCtx,proved⟩

theorem rawFiniteFrontier_reads_site
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {yes no : ℕ} (C : NamedRawFrontierCodec E nums yes no)
    {s : Finset SignedRawSite} {ctx : ℕ} (hCtx : RawFiniteFrontier (E:=E) C.row s ctx)
    {r : SignedRawSite} (hr : r∈s) : rawMem E (C.row r) ctx :=
  (hCtx (C.row r)).mpr ⟨r,hr,rfl⟩

end InvariantsUniversality.GregoryFragment.AdmissibleHenkin

#print axioms InvariantsUniversality.GregoryFragment.AdmissibleHenkin.actual_certifiedFrontier_from_atomic_matrix
