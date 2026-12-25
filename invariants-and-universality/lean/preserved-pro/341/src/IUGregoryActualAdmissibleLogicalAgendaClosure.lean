import IUGregoryActualAdmissibleLogicalProofMoves
import IUGregoryActualAdmissibleTwoSeedFairBranch

open Set Function
open scoped Classical

namespace InvariantsUniversality.GregoryFragment.AdmissibleHenkin

theorem actual_close_negative_conjunction
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega yes no fixed : ℕ}
    [DecidableEq SignedRawSite] (H : OmegaStandard E nums omega)
    (C : NamedRawFrontierCodec E nums yes no)
    (ext : ∀ a b,(∀ x,rawMem E x a↔rawMem E x b)→a=b)
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b)
    (ins : HasInternalInsert (rawMem E)) (coll : CollectsBoundedOverTuple (rawMem E))
    (sep : SeparatesBoundedPredicates (rawMem E)) (union : HasInternalUnion (rawMem E))
    {m : ℕ} (q : DeltaFormula (m+3)) (parameters : Fin m→ℕ)
    (arms : NativeNamedLogicArms E nums omega yes no fixed
      (fun j e c=>q.realize (rawMem E) (Fin.snoc (Fin.snoc (Fin.snoc parameters j) e) c)))
    {n p body : ℕ} (t : Fin n→ℕ) {s : Finset SignedRawSite}
    (shape : ModelsSetPair (rawMem E) p (nums 3) body) (pNo : rawSiteSign false p t∈s)
    (proved : ∀ child,rawMem E child body→CertifiedRawFrontier C
      (fun j e c=>q.realize (rawMem E) (Fin.snoc (Fin.snoc (Fin.snoc parameters j) e) c))
      (insert (rawSiteSign false child t) s)) :
    CertifiedRawFrontier C
      (fun j e c=>q.realize (rawMem E) (Fin.snoc (Fin.snoc (Fin.snoc parameters j) e) c)) s := by
  let R := rawMem E
  let rule (j e c : ℕ) := q.realize R (Fin.snoc (Fin.snoc (Fin.snoc parameters j) e) c)
  obtain ⟨ctx,hCtx⟩ := exists_actual_finiteFrontier H ins C.row s
  obtain ⟨args,tagged,each⟩ := C.actual_conjunction_moves H ext t shape
  have oneParent : RawSignedRowAt R ctx no (C.packet ⟨n,p,t⟩) :=
    ⟨C.row (false,⟨n,p,t⟩),rawFiniteFrontier_reads_site C hCtx pNo,C.row_exact _⟩
  have children (i : ℕ) (hi : R i body) :
      ∃ selected earlier oldProof,ModelsSetPair R selected i args ∧
        RawProofCertificate R rule earlier oldProof ∧
        ∀ row,R row earlier→R row ctx ∨ ModelsSetPair R row no selected := by
    obtain ⟨earlier,cert,hEarlier,h⟩ := proved i hi
    exact ⟨C.packet ⟨n,i,t⟩,earlier,cert,each i,h,
      rawFrontier_insert_cases C (false,⟨n,i,t⟩) hCtx hEarlier⟩
  obtain ⟨evidence,roots,pool,formed,poolOK,covered⟩ :=
    actual_negative_conjunction_rule_formation R pair coll sep union q parameters omega
      (nums 3) yes no ctx (C.packet ⟨n,p,t⟩) body args oneParent tagged children
  obtain ⟨cert,checked⟩ := actual_certified_graft R pair ins union
    (arms.conjunction false ctx evidence roots formed) poolOK covered
  exact ⟨ctx,cert,hCtx,checked⟩

/-- All genuine logical requests are closed under native
certificate construction. The countably branching false-and
case uses actual bounded collection; the existential case uses
one real fresh name for this finite frontier, not a global bound
on all future names. -/
theorem actual_rawLogicalAgenda_respects_closure
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega yes no fixed : ℕ}
    [DecidableEq SignedRawSite] (H : OmegaStandard E nums omega)
    (C : NamedRawFrontierCodec E nums yes no)
    (ext : ∀ a b,(∀ x,rawMem E x a↔rawMem E x b)→a=b)
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b)
    (ins : HasInternalInsert (rawMem E)) (coll : CollectsBoundedOverTuple (rawMem E))
    (sep : SeparatesBoundedPredicates (rawMem E)) (union : HasInternalUnion (rawMem E))
    {m : ℕ} (q : DeltaFormula (m+3)) (parameters : Fin m→ℕ)
    {seedNames : Finset ℕ} (hSeed : RawFiniteFrontier (E:=E) nums seedNames fixed)
    (arms : NativeNamedLogicArms E nums omega yes no fixed
      (fun j e c=>q.realize (rawMem E) (Fin.snoc (Fin.snoc (Fin.snoc parameters j) e) c))) :
    ∀ job : RawLogicalAgenda E nums,(rawLogicalRequest job).RespectsClosure
      (CertifiedRawFrontier C
        (fun j e c=>q.realize (rawMem E) (Fin.snoc (Fin.snoc (Fin.snoc parameters j) e) c))) := by
  let R := rawMem E
  let rule (j e c : ℕ) := q.realize R (Fin.snoc (Fin.snoc (Fin.snoc parameters j) e) c)
  rintro (site|⟨sign,⟨n,p,c,t⟩,shape⟩|⟨⟨n,p,b,c,t⟩,shape,hc⟩|
      ⟨⟨n,p,b,t⟩,shape⟩|⟨⟨n,p,c,t⟩,shape⟩|⟨⟨n,p,c,a,t⟩,shape⟩) s hp alt
  · obtain ⟨ctx,hCtx⟩ := exists_actual_finiteFrontier H ins C.row s
    exact actual_classical_split_frontier H C pair ins union rule arms.structural hCtx site
      (alt (true,site) (Or.inl rfl)) (alt (false,site) (Or.inr rfl))
  · exact arms.close_negation_move H C ext pair ins union sign t shape
      (hp (Finset.mem_singleton_self _)) (alt (rawSiteSign (!sign) c t) rfl)
  · exact arms.close_positive_conjunction_move H C ext pair ins union t shape hc
      (hp (Finset.mem_singleton_self _)) (alt (rawSiteSign true c t) rfl)
  · exact actual_close_negative_conjunction H C ext pair ins coll sep union q parameters arms t shape
      (hp (Finset.mem_singleton_self _))
      (fun child hc=>alt (rawSiteSign false child t) ⟨child,hc,rfl⟩)
  · obtain ⟨ctx,hCtx⟩ := exists_actual_finiteFrontier H ins C.row s
    obtain ⟨a,fixedFree,ctxFree⟩ := actual_finite_frontier_has_eigenname H C hSeed hCtx
    exact arms.close_binder_move H C ext pair ins union true t a hCtx shape
      (hp (Finset.mem_singleton_self _)) ⟨fixedFree,ctxFree⟩
      (alt (rawSiteSign true c (Fin.snoc t a)) ⟨a,rfl⟩)
  · obtain ⟨ctx,hCtx⟩ := exists_actual_finiteFrontier H ins C.row s
    exact arms.close_binder_move H C ext pair ins union false t a hCtx shape
      (hp (Finset.mem_singleton_self _)) trivial (alt (rawSiteSign false c (Fin.snoc t a)) rfl)

end InvariantsUniversality.GregoryFragment.AdmissibleHenkin

#print axioms InvariantsUniversality.GregoryFragment.AdmissibleHenkin.actual_rawLogicalAgenda_respects_closure
