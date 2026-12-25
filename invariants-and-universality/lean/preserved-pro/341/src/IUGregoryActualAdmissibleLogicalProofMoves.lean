import IUGregoryActualAdmissibleFrontierMoves
import IUGregoryActualAdmissibleRawLogicalAgenda
import IUGregoryActualAdmissibleConjunctionFormation
import IUGregoryActualAdmissibleFiniteEigenname
import IUGregoryActualAdmissibleBinderInference

open Function
open scoped Classical

namespace InvariantsUniversality.GregoryFragment.AdmissibleHenkin

/-- One typed local rule expands the concrete checked matrix arms,
not any assumption about consequences or about provisional models. -/
structure NativeNamedLogicArms (E : ℕ→ℕ→Bool) (nums : ℕ→ℕ)
    (omega yes no fixed : ℕ) (rule : ℕ→ℕ→ℕ→Prop) : Prop where
  structural : ∀ ctx e children,RawSignedStructuralRule (rawMem E) yes no ctx e children →
    rule ctx e children
  negation : ∀ b ctx e children,
    RawNamedNegationRule (rawMem E) b omega (nums 1) yes no ctx e children → rule ctx e children
  conjunction : ∀ b ctx e children,
    RawNamedConjunctionProofRule (rawMem E) b omega (nums 3) yes no ctx e children → rule ctx e children
  binder : ∀ b ctx e children,
    RawNamedBinderProofRule (rawMem E) b omega (nums 2) yes no fixed ctx e children → rule ctx e children

namespace NativeNamedLogicArms

variable {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega yes no fixed : ℕ}
variable {rule : ℕ→ℕ→ℕ→Prop} (arms : NativeNamedLogicArms E nums omega yes no fixed rule)
variable [DecidableEq SignedRawSite]
variable (H : OmegaStandard E nums omega) (C : NamedRawFrontierCodec E nums yes no)
variable (ext : ∀ a b,(∀ z,rawMem E z a↔rawMem E z b)→a=b)
variable (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b)
variable (ins : HasInternalInsert (rawMem E)) (union : HasInternalUnion (rawMem E))

include arms H pair ins union in
theorem close_doubly_signed
    {n p : ℕ} (t : Fin n→ℕ) {s : Finset SignedRawSite}
    (pos : rawSiteSign true p t∈s) (neg : rawSiteSign false p t∈s) :
    CertifiedRawFrontier C rule s := by
  obtain ⟨ctx,hCtx⟩ := exists_actual_finiteFrontier H ins C.row s
  apply actual_closed_leaf_frontier H C pair ins union rule hCtx (e:=C.packet ⟨n,p,t⟩)
  apply arms.structural
  exact Or.inl ⟨C.row (true,⟨n,p,t⟩),C.row (false,⟨n,p,t⟩),C.packet ⟨n,p,t⟩,
    rawFiniteFrontier_reads_site C hCtx pos,rawFiniteFrontier_reads_site C hCtx neg,
    C.row_exact _,C.row_exact _⟩

include arms H ext pair ins union in
theorem close_negation_move
    (positive : Bool) {n p q : ℕ} (t : Fin n→ℕ) {s : Finset SignedRawSite}
    (shape : ModelsSetPair (rawMem E) p (nums 1) q)
    (haveParent : rawSiteSign positive p t∈s)
    (child : CertifiedRawFrontier C rule (insert (rawSiteSign (!positive) q t) s)) :
    CertifiedRawFrontier C rule s := by
  obtain ⟨ctx,hCtx⟩ := exists_actual_finiteFrontier H ins C.row s
  let old : SignedRawSite := (positive,⟨n,p,t⟩)
  let new : SignedRawSite := (!positive,⟨n,q,t⟩)
  have parent : RawSignedRowAt (rawMem E) ctx (if positive then yes else no) (C.packet old.2) :=
    ⟨C.row old,rawFiniteFrontier_reads_site C hCtx haveParent,C.row_exact old⟩
  have occurrence := C.actual_negation_move H ext t shape
  obtain ⟨evidence,packet⟩ := pair (C.packet old.2) (C.packet new.2)
  apply actual_one_signed_child_frontier H C pair ins union rule hCtx new child
  intro children closure
  have adjust : (if new.1 then yes else no)=(if positive then no else yes) := by cases positive <;> rfl
  rw [adjust] at closure
  exact ⟨evidence,arms.negation positive ctx evidence children
    ⟨C.packet old.2,C.packet new.2,packet,parent,occurrence,closure⟩⟩

include arms H ext pair ins union in
theorem close_positive_conjunction_move
    {n p body q : ℕ} (t : Fin n→ℕ) {s : Finset SignedRawSite}
    (shape : ModelsSetPair (rawMem E) p (nums 3) body) (hq : rawMem E q body)
    (haveParent : rawSiteSign true p t∈s)
    (child : CertifiedRawFrontier C rule (insert (rawSiteSign true q t) s)) :
    CertifiedRawFrontier C rule s := by
  obtain ⟨ctx,hCtx⟩ := exists_actual_finiteFrontier H ins C.row s
  let old : SignedRawSite := (true,⟨n,p,t⟩)
  let new : SignedRawSite := (true,⟨n,q,t⟩)
  have parent : RawSignedRowAt (rawMem E) ctx yes (C.packet old.2) :=
    ⟨C.row old,rawFiniteFrontier_reads_site C hCtx haveParent,C.row_exact old⟩
  obtain ⟨args,formed,childrenRead⟩ := C.actual_conjunction_moves H ext t shape
  obtain ⟨rest,hRest⟩ := pair args (C.packet new.2)
  obtain ⟨tail,hTail⟩ := pair body rest
  obtain ⟨evidence,hEvidence⟩ := pair (C.packet old.2) tail
  apply actual_one_signed_child_frontier H C pair ins union rule hCtx new child
  intro children closure
  exact ⟨evidence,arms.conjunction true ctx evidence children
    ⟨C.packet old.2,tail,body,rest,args,C.packet new.2,hEvidence,hTail,hRest,parent,formed,
      ⟨⟨q,hq,childrenRead q⟩,closure⟩⟩⟩

include arms H ext pair ins union in
theorem close_binder_move
    (positive : Bool) {n p q : ℕ} (t : Fin n→ℕ) (a : ℕ) {s : Finset SignedRawSite} {ctx : ℕ}
    (hCtx : RawFiniteFrontier (E:=E) C.row s ctx)
    (shape : ModelsSetPair (rawMem E) p (nums 2) q)
    (haveParent : rawSiteSign positive p t∈s)
    (fresh : if positive then ¬rawMem E (nums a) fixed ∧ RawContextFresh (rawMem E) ctx (nums a) else True)
    (child : CertifiedRawFrontier C rule (insert (rawSiteSign positive q (Fin.snoc t a)) s)) :
    CertifiedRawFrontier C rule s := by
  let old : SignedRawSite := (positive,⟨n,p,t⟩)
  let new : SignedRawSite := (positive,⟨n+1,q,Fin.snoc t a⟩)
  have parent : RawSignedRowAt (rawMem E) ctx (if positive then yes else no) (C.packet old.2) :=
    ⟨C.row old,rawFiniteFrontier_reads_site C hCtx haveParent,C.row_exact old⟩
  have formed := C.actual_binder_move H ext t a pair ins shape
  obtain ⟨tail,hTail⟩ := pair (C.packet new.2) (nums a)
  obtain ⟨evidence,hEvidence⟩ := pair (C.packet old.2) tail
  apply actual_one_signed_child_frontier H C pair ins union rule hCtx new child
  intro children closure
  exact ⟨evidence,arms.binder positive ctx evidence children
    ⟨C.packet old.2,tail,C.packet new.2,nums a,hEvidence,hTail,parent,formed,fresh,closure⟩⟩

end NativeNamedLogicArms
end InvariantsUniversality.GregoryFragment.AdmissibleHenkin

#print axioms InvariantsUniversality.GregoryFragment.AdmissibleHenkin.NativeNamedLogicArms.close_negation_move
#print axioms InvariantsUniversality.GregoryFragment.AdmissibleHenkin.NativeNamedLogicArms.close_binder_move
