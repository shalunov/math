import IUGregoryActualAdmissibleBranchAtomicConflicts
import Mathlib.Tactic.FinCases

open Set Function
open scoped Classical

namespace InvariantsUniversality.GregoryFragment.AdmissibleHenkin

namespace ActualNamedAtomProbes

def equalityAt {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} (P : ActualNamedAtomProbes E nums)
    (a b : ℕ) : NamedEqualityOperand E nums :=
  ⟨2,P.eqRoot,![a,b],id,P.eqTyped⟩

def relationAt {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} (P : ActualNamedAtomProbes E nums)
    (k l : ℕ) (t : Fin k→ℕ) : NamedRelationOperand E nums k l :=
  ⟨k,P.relationRoot k l,t,id,P.relationTyped k l⟩

end ActualNamedAtomProbes

/-- On one fully decided open branch, equality is the signed value
of the actual identity probe, and ordinary relations are those of
their actual identity-slot probes. The contradiction certificates
force equivalence, relation congruence and exact agreement with
arbitrary typed occurrences. -/
def rawBranchAtoms_of_open_frontier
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
    (S : Set SignedRawSite) (L : RawSignedBranchLogic E nums S)
    (openFin : ∀ s : Finset SignedRawSite,(↑s : Set SignedRawSite) ⊆ S→¬CertifiedRawFrontier C rule s)
    (P : ActualNamedAtomProbes E nums) :
    RawSignedBranchAtoms E nums S := by
  let V (a b : ℕ) := (true,(P.equalityAt a b).site)∈S
  let atoms (k l : ℕ) (t : Fin k→ℕ) := (true,(P.relationAt k l t).site)∈S
  have eqYes {n : ℕ} (names : Fin (n+1)→ℕ) (neg : NamedEqualityOperand E nums)
      (ends : names 0=neg.left ∧ names (Fin.last n)=neg.right)
      (edges : ∀ i : Fin n,∃ atom : NamedEqualityOperand E nums,
          (true,atom.site)∈S ∧
            ((atom.left=names i.castSucc ∧ atom.right=names ⟨i.val+1,Nat.succ_lt_succ i.isLt⟩) ∨
             (atom.right=names i.castSucc ∧ atom.left=names ⟨i.val+1,Nat.succ_lt_succ i.isLt⟩))) :
      (true,neg.site)∈S := by
    rcases L.decides (root:=neg.root) neg.names with pos|negative
    · exact pos
    · exact (open_frontier_excludes_equality_path H C ext pair ins union rule allow S openFin
        names neg ends negative edges).elim
  have refl (a : ℕ) : V a a :=
    eqYes (![a] : Fin 1→ℕ) (P.equalityAt a a) ⟨rfl,rfl⟩ (fun i=>i.elim0)
  have symm {a b : ℕ} (h : V a b) : V b a := by
    apply eqYes (![b,a] : Fin 2→ℕ) (P.equalityAt b a) ⟨rfl,rfl⟩
    intro i
    fin_cases i
    exact ⟨P.equalityAt a b,h,Or.inr ⟨rfl,rfl⟩⟩
  have trans {a b c : ℕ} (ha : V a b) (hb : V b c) : V a c := by
    apply eqYes (![a,b,c] : Fin 3→ℕ) (P.equalityAt a c) ⟨rfl,rfl⟩
    intro i
    fin_cases i
    · exact ⟨P.equalityAt a b,ha,Or.inl ⟨rfl,rfl⟩⟩
    · exact ⟨P.equalityAt b c,hb,Or.inl ⟨rfl,rfl⟩⟩
  have transportEq (p q : NamedEqualityOperand E nums)
      (hl : p.left=q.left) (hr : p.right=q.right) (pos : (true,p.site)∈S) : (true,q.site)∈S := by
    apply eqYes (![q.left,q.right] : Fin 2→ℕ) q ⟨rfl,rfl⟩
    intro i
    fin_cases i
    exact ⟨p,pos,Or.inl ⟨hl,hr⟩⟩
  have transportRel {k l : ℕ} (p q : NamedRelationOperand E nums k l)
      (eqs : ∀ i,V (p.value i) (q.value i)) (pos : (true,p.site)∈S) : (true,q.site)∈S := by
    rcases L.decides (root:=q.root) q.names with yes|no
    · exact yes
    · exact (open_frontier_excludes_ordinary_congruence H C ext pair ins union rule allow S openFin
        p q pos no (fun i=>⟨P.equalityAt (p.value i) (q.value i),eqs i,rfl,rfl⟩)).elim
  refine ⟨V,⟨refl,@symm,@trans⟩,atoms,?_,?_,?_⟩
  · intro k l s t agree
    exact ⟨transportRel (P.relationAt k l s) (P.relationAt k l t) agree,
      transportRel (P.relationAt k l t) (P.relationAt k l s) (fun i=>symm (agree i))⟩
  · intro n root e t typed
    let p : NamedEqualityOperand E nums := ⟨n,root,t,e,typed⟩
    let q := P.equalityAt p.left p.right
    exact ⟨transportEq p q rfl rfl,transportEq q p rfl rfl⟩
  · intro n k root l e t typed
    let p : NamedRelationOperand E nums k l := ⟨n,root,t,e,typed⟩
    let q := P.relationAt k l (t ∘ e)
    exact ⟨transportRel p q (fun i=>refl (p.value i)),transportRel q p (fun i=>refl (p.value i))⟩

end InvariantsUniversality.GregoryFragment.AdmissibleHenkin

#print axioms InvariantsUniversality.GregoryFragment.AdmissibleHenkin.rawBranchAtoms_of_open_frontier
