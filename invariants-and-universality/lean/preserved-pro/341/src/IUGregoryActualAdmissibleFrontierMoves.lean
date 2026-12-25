import IUGregoryActualAdmissibleCertifiedFrontier
import IUGregoryActualAdmissibleNamedMovesFormation
import Mathlib.Tactic.FinCases

open Set Function
open scoped Classical

namespace InvariantsUniversality.GregoryFragment.AdmissibleHenkin

/-- This is the exact raw subset needed by a rule child. The upper
sequent reads the old finite context and the actual signed entry
at the same named packet. -/
theorem rawFrontier_insert_cases
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {yes no : ℕ}
    [DecidableEq SignedRawSite]
    (C : NamedRawFrontierCodec E nums yes no)
    {s : Finset SignedRawSite} {ctx child : ℕ} (entry : SignedRawSite)
    (hOld : RawFiniteFrontier (E:=E) C.row s ctx)
    (hChild : RawFiniteFrontier (E:=E) C.row (insert entry s) child) :
    ∀ row,rawMem E row child→ rawMem E row ctx ∨
      ModelsSetPair (rawMem E) row (if entry.1 then yes else no) (C.packet entry.2) := by
  intro row h
  obtain ⟨r,hr,eq⟩ := (hChild row).mp h
  rcases Finset.mem_insert.mp hr with eqEntry|old
  · subst r
    exact Or.inr (eq.symm ▸ C.row_exact entry)
  · exact Or.inl ((hOld row).mpr ⟨r,old,eq⟩)

theorem certifiedFrontier_monotone_of_weakening
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega yes no : ℕ}
    [DecidableEq SignedRawSite] (H : OmegaStandard E nums omega)
    (C : NamedRawFrontierCodec E nums yes no)
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b)
    (ins : HasInternalInsert (rawMem E)) (union : HasInternalUnion (rawMem E))
    (rule : ℕ→ℕ→ℕ→Prop)
    (structural : ∀ ctx e children,RawSignedStructuralRule (rawMem E) yes no ctx e children →
      rule ctx e children) :
    Monotone (CertifiedRawFrontier C rule) := by
  intro s t sub proof
  obtain ⟨old,cert,hOld,hProof⟩ := proof
  obtain ⟨ctx,hCtx⟩ := exists_actual_finiteFrontier H ins C.row t
  let R := rawMem E
  have empty : ∀ a,¬R a (nums 0) := fun a ha=>Bool.false_ne_true ((H.1 a).symm.trans ha)
  obtain ⟨q,h⟩ := actual_certified_finite_graft R pair (nums 0) empty ins union
    (judgment:=ctx) (![old] : Fin 1→ℕ)
    (fun i=>by have eq : i=0 := Subsingleton.elim _ _; subst i; exact ⟨cert,hProof⟩)
    (by
      intro roots children seen _
      obtain ⟨mem,tail,shape⟩ := seen 0
      exact ⟨roots 0,structural ctx (roots 0) children
        (Or.inr (Or.inl ⟨mem,old,tail,shape,actual_finiteFrontier_subset sub hOld hCtx⟩))⟩)
  exact ⟨ctx,q,hCtx,h⟩

/-- Supply the single signed child of a logical rule by a literal
finite graft. The local inference body is still checked by the rule
matrix; this lemma only handles context growth and proof formation. -/
theorem actual_one_signed_child_frontier
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega yes no : ℕ}
    [DecidableEq SignedRawSite] (H : OmegaStandard E nums omega)
    (C : NamedRawFrontierCodec E nums yes no)
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b)
    (ins : HasInternalInsert (rawMem E)) (union : HasInternalUnion (rawMem E))
    (rule : ℕ→ℕ→ℕ→Prop) {s : Finset SignedRawSite} {ctx : ℕ}
    (hCtx : RawFiniteFrontier (E:=E) C.row s ctx) (entry : SignedRawSite)
    (proved : CertifiedRawFrontier C rule (insert entry s))
    (form : ∀ children,
      RawSignedCaseChild (rawMem E) ctx (if entry.1 then yes else no) (C.packet entry.2) children →
      ∃ evidence,rule ctx evidence children) :
    CertifiedRawFrontier C rule s := by
  obtain ⟨earlier,childProof,hEarlier,hProof⟩ := proved
  let R := rawMem E
  have empty : ∀ a,¬R a (nums 0) := fun a ha=>Bool.false_ne_true ((H.1 a).symm.trans ha)
  obtain ⟨cert,h⟩ := actual_certified_finite_graft R pair (nums 0) empty ins union
    (judgment:=ctx) (![earlier] : Fin 1→ℕ)
    (fun i=>by have eq : i=0 := Subsingleton.elim _ _; subst i; exact ⟨childProof,hProof⟩)
    (by
      intro roots children seen _
      obtain ⟨mem,tail,shape⟩ := seen 0
      exact form children ⟨roots 0,earlier,tail,mem,shape,rawFrontier_insert_cases C entry hCtx hEarlier⟩)
  exact ⟨ctx,cert,hCtx,h⟩

theorem actual_classical_split_frontier
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega yes no : ℕ}
    [DecidableEq SignedRawSite] (H : OmegaStandard E nums omega)
    (C : NamedRawFrontierCodec E nums yes no)
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b)
    (ins : HasInternalInsert (rawMem E)) (union : HasInternalUnion (rawMem E))
    (rule : ℕ→ℕ→ℕ→Prop)
    (structural : ∀ ctx e children,RawSignedStructuralRule (rawMem E) yes no ctx e children →
      rule ctx e children)
    {s : Finset SignedRawSite} {ctx : ℕ} (hCtx : RawFiniteFrontier (E:=E) C.row s ctx)
    (site : NamedRawSite) (pos : CertifiedRawFrontier C rule (insert (true,site) s))
    (neg : CertifiedRawFrontier C rule (insert (false,site) s)) :
    CertifiedRawFrontier C rule s := by
  obtain ⟨p,pCert,hP,hp⟩ := pos
  obtain ⟨q,qCert,hQ,hq⟩ := neg
  let R := rawMem E
  have empty : ∀ a,¬R a (nums 0) := fun a ha=>Bool.false_ne_true ((H.1 a).symm.trans ha)
  obtain ⟨cert,h⟩ := actual_certified_finite_graft R pair (nums 0) empty ins union
    (judgment:=ctx) (![p,q] : Fin 2→ℕ)
    (by intro i; fin_cases i; exact ⟨pCert,hp⟩; exact ⟨qCert,hq⟩)
    (by
      intro roots children seen _
      obtain ⟨hpMem,pTail,pPair⟩ := seen 0
      obtain ⟨hqMem,qTail,qPair⟩ := seen 1
      exact ⟨C.packet site,structural ctx (C.packet site) children
        (Or.inr (Or.inr
          ⟨⟨roots 0,p,pTail,hpMem,pPair,rawFrontier_insert_cases C (true,site) hCtx hP⟩,
           ⟨roots 1,q,qTail,hqMem,qPair,rawFrontier_insert_cases C (false,site) hCtx hQ⟩⟩))⟩)
  exact ⟨ctx,cert,hCtx,h⟩

theorem actual_closed_leaf_frontier
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega yes no : ℕ}
    (H : OmegaStandard E nums omega)
    (C : NamedRawFrontierCodec E nums yes no)
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b)
    (ins : HasInternalInsert (rawMem E)) (union : HasInternalUnion (rawMem E))
    (rule : ℕ→ℕ→ℕ→Prop)
    {s : Finset SignedRawSite} {ctx e : ℕ} (hCtx : RawFiniteFrontier (E:=E) C.row s ctx)
    (valid : rule ctx e (nums 0)) :
    CertifiedRawFrontier C rule s := by
  have empty : ∀ a,¬rawMem E a (nums 0) :=
    fun a ha=>Bool.false_ne_true ((H.1 a).symm.trans ha)
  obtain ⟨cert,proved⟩ := actual_certified_graft (rawMem E) pair ins union
    (pool:=nums 0) valid (fun p h=>(empty p h).elim) (fun p h=>(empty p h).elim)
  exact ⟨ctx,cert,hCtx,proved⟩

end InvariantsUniversality.GregoryFragment.AdmissibleHenkin

#print axioms InvariantsUniversality.GregoryFragment.AdmissibleHenkin.certifiedFrontier_monotone_of_weakening
#print axioms InvariantsUniversality.GregoryFragment.AdmissibleHenkin.actual_one_signed_child_frontier
#print axioms InvariantsUniversality.GregoryFragment.AdmissibleHenkin.actual_classical_split_frontier
