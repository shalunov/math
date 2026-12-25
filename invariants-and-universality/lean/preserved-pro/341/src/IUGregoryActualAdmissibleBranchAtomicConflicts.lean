import IUGregoryActualAdmissibleCertifiedFrontier
import IUGregoryActualAdmissibleEqualityPathFormation
import IUGregoryActualAdmissibleRawBranchModel

open Set Function
open scoped Classical

namespace InvariantsUniversality.GregoryFragment.AdmissibleHenkin

structure NamedEqualityOperand (E : ℕ→ℕ→Bool) (nums : ℕ→ℕ) where
  width : ℕ
  root : ℕ
  names : Fin width→ℕ
  slots : Fin 2→Fin width
  typed : TypedRawAtomTape (E:=E) nums root (nums 0) (nums 0) slots

namespace NamedEqualityOperand

def site {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} (q : NamedEqualityOperand E nums) : NamedRawSite :=
  ⟨q.width,q.root,q.names⟩

def left {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} (q : NamedEqualityOperand E nums) := q.names (q.slots 0)
def right {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} (q : NamedEqualityOperand E nums) := q.names (q.slots 1)

end NamedEqualityOperand

structure NamedRelationOperand (E : ℕ→ℕ→Bool) (nums : ℕ→ℕ) (k l : ℕ) where
  width : ℕ
  root : ℕ
  names : Fin width→ℕ
  slots : Fin k→Fin width
  typed : TypedRawAtomTape (E:=E) nums root (nums 0) (nums (l+1)) slots

namespace NamedRelationOperand

def site {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {k l : ℕ}
    (q : NamedRelationOperand E nums k l) : NamedRawSite :=
  ⟨q.width,q.root,q.names⟩

def value {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {k l : ℕ}
    (q : NamedRelationOperand E nums k l) (i : Fin k) := q.names (q.slots i)

end NamedRelationOperand

/-- A closed actual proof cannot coexist with these finitely many
branch rows. The endpoint equality and every positive edge are
represented by their real typed physical occurrences. -/
theorem open_frontier_excludes_equality_path
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega yes no : ℕ}
    (H : OmegaStandard E nums omega) (C : NamedRawFrontierCodec E nums yes no)
    (ext : ∀ a b,(∀ z,rawMem E z a↔rawMem E z b)→a=b)
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b)
    (ins : HasInternalInsert (rawMem E)) (union : HasInternalUnion (rawMem E))
    (rule : ℕ→ℕ→ℕ→Prop)
    (allow : ∀ ctx cert children,
      (DeltaFormula.rawAtomicClashCertificateF (n:=8) 0 1 2 3 4 5 6 7).realize
        (rawMem E) ![omega,nums 0,nums 1,nums 2,yes,no,ctx,cert] →
      rule ctx cert children)
    (S : Set SignedRawSite)
    (openFin : ∀ s : Finset SignedRawSite,(↑s : Set SignedRawSite) ⊆ S→¬CertifiedRawFrontier C rule s)
    {n : ℕ} (names : Fin (n+1)→ℕ) (neg : NamedEqualityOperand E nums)
    (boundaries : names 0=neg.left ∧ names (Fin.last n)=neg.right)
    (inNeg : (false,neg.site)∈S)
    (edges : ∀ i : Fin n,∃ atom : NamedEqualityOperand E nums,
      (true,atom.site)∈S ∧
        ((atom.left=names i.castSucc ∧ atom.right=names ⟨i.val+1,Nat.succ_lt_succ i.isLt⟩) ∨
         (atom.right=names i.castSucc ∧ atom.left=names ⟨i.val+1,Nat.succ_lt_succ i.isLt⟩))) :
    False := by
  classical
  choose atoms selected using edges
  let pos : Fin n→SignedRawSite := fun i=>(true,(atoms i).site)
  let s : Finset SignedRawSite := insert (false,neg.site) (Finset.univ.image pos)
  have sub : (↑s : Set SignedRawSite) ⊆ S := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl|h
    · exact inNeg
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact (selected i).1
  obtain ⟨ctx,hCtx⟩ := exists_actual_finiteFrontier H ins C.row s
  have positive (i : Fin n) : rawMem E (C.row (true,(atoms i).site)) ctx :=
    rawFiniteFrontier_reads_site C hCtx
      (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩))
  have negative : rawMem E (C.row (false,neg.site)) ctx :=
    rawFiniteFrontier_reads_site C hCtx (Finset.mem_insert_self _ _)
  have pathEdges (i : Fin n) : ∃ cert,
      RawEqualityWitness (rawMem E) omega (nums 0) (nums 1) (nums 2) yes ctx cert
        (nums (names i.castSucc)) (nums (names ⟨i.val+1,Nat.succ_lt_succ i.isLt⟩)) ∨
      RawEqualityWitness (rawMem E) omega (nums 0) (nums 1) (nums 2) yes ctx cert
        (nums (names ⟨i.val+1,Nat.succ_lt_succ i.isLt⟩)) (nums (names i.castSucc)) := by
    let atom := atoms i
    obtain ⟨cert,witness⟩ := C.actual_equality_witness H pair ins atom.names atom.slots true atom.typed (positive i)
    change RawEqualityWitness (rawMem E) omega (nums 0) (nums 1) (nums 2) yes ctx cert
      (nums atom.left) (nums atom.right) at witness
    rcases (selected i).2 with ⟨hl,hr⟩|⟨hr,hl⟩
    · exact ⟨cert,Or.inl (hl ▸ hr ▸ witness)⟩
    · exact ⟨cert,Or.inr (hl ▸ hr ▸ witness)⟩
  obtain ⟨chain,bank,formed⟩ := actual_namedEqualityPath_formation H pair ins names pathEdges
  obtain ⟨cert,witness⟩ := C.actual_equality_witness H pair ins neg.names neg.slots false neg.typed negative
  rw [boundaries.1,boundaries.2] at formed
  apply openFin s sub
  exact actual_certifiedFrontier_from_atomic_matrix H C ext pair ins union rule allow hCtx
    (Or.inl ⟨nums n,nums (n+1),chain,bank,nums neg.left,nums neg.right,cert,formed,witness⟩)

theorem open_frontier_excludes_ordinary_congruence
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega yes no : ℕ}
    (H : OmegaStandard E nums omega) (C : NamedRawFrontierCodec E nums yes no)
    (ext : ∀ a b,(∀ z,rawMem E z a↔rawMem E z b)→a=b)
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b)
    (ins : HasInternalInsert (rawMem E)) (union : HasInternalUnion (rawMem E))
    (rule : ℕ→ℕ→ℕ→Prop)
    (allow : ∀ ctx cert children,
      (DeltaFormula.rawAtomicClashCertificateF (n:=8) 0 1 2 3 4 5 6 7).realize
        (rawMem E) ![omega,nums 0,nums 1,nums 2,yes,no,ctx,cert] →
      rule ctx cert children)
    (S : Set SignedRawSite)
    (openFin : ∀ s : Finset SignedRawSite,(↑s : Set SignedRawSite) ⊆ S→¬CertifiedRawFrontier C rule s)
    {k l : ℕ} (pos neg : NamedRelationOperand E nums k l)
    (inPos : (true,pos.site)∈S) (inNeg : (false,neg.site)∈S)
    (coordinates : ∀ i : Fin k,∃ eq : NamedEqualityOperand E nums,
      (true,eq.site)∈S ∧ eq.left=pos.value i ∧ eq.right=neg.value i) :
    False := by
  classical
  choose atoms selected using coordinates
  let choices : Fin k→SignedRawSite := fun i=>(true,(atoms i).site)
  let s : Finset SignedRawSite := insert (true,pos.site) (insert (false,neg.site) (Finset.univ.image choices))
  have sub : (↑s : Set SignedRawSite) ⊆ S := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl|h
    · exact inPos
    rcases Finset.mem_insert.mp h with rfl|h'
    · exact inNeg
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h'
      exact (selected i).1
  obtain ⟨ctx,hCtx⟩ := exists_actual_finiteFrontier H ins C.row s
  have positive : rawMem E (C.row (true,pos.site)) ctx :=
    rawFiniteFrontier_reads_site C hCtx (Finset.mem_insert_self _ _)
  have negative : rawMem E (C.row (false,neg.site)) ctx :=
    rawFiniteFrontier_reads_site C hCtx (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have edge (i : Fin k) : ∃ cert,
      RawEqualityWitness (rawMem E) omega (nums 0) (nums 1) (nums 2) yes ctx cert
        (nums (pos.value i)) (nums (neg.value i)) := by
    let e := atoms i
    have hit : rawMem E (C.row (true,e.site)) ctx :=
      rawFiniteFrontier_reads_site C hCtx (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩)))
    obtain ⟨cert,checked⟩ := C.actual_equality_witness H pair ins e.names e.slots true e.typed hit
    change RawEqualityWitness (rawMem E) omega (nums 0) (nums 1) (nums 2) yes ctx cert
      (nums e.left) (nums e.right) at checked
    exact ⟨cert,(selected i).2.1 ▸ (selected i).2.2 ▸ checked⟩
  obtain ⟨p,q,v,w,bank,checked⟩ := C.actual_ordinary_atomic_clash_matrix H pair ins
    pos.names neg.names pos.slots neg.slots pos.typed neg.typed positive negative edge
  apply openFin s sub
  exact actual_certifiedFrontier_from_atomic_matrix H C ext pair ins union rule allow hCtx
    (Or.inr ⟨nums (l+1),nums k,C.row (true,pos.site),C.row (false,neg.site),p,q,v,w,bank,checked⟩)

end InvariantsUniversality.GregoryFragment.AdmissibleHenkin

#print axioms InvariantsUniversality.GregoryFragment.AdmissibleHenkin.open_frontier_excludes_equality_path
#print axioms InvariantsUniversality.GregoryFragment.AdmissibleHenkin.open_frontier_excludes_ordinary_congruence
