import IUGregoryActualAdmissibleAtomicClashMatrices
import IUGregoryActualAdmissibleNamedAtomicFormation
import IUGregoryActualPairedRawRegisterBlockFormation
import Mathlib.Tactic.FinCases

open Function
universe atomD

namespace InvariantsUniversality.GregoryFragment.AdmissibleHenkin

/-- Form a real register object for either finite conflict matrix,
without a finished raw certificate parameter. -/
theorem actual_rawAtomicClashCertificate_exists
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega yes no ctx : ℕ}
    (H : OmegaStandard E nums omega)
    (ext : ∀ a b,(∀ z,rawMem E z a↔rawMem E z b)→a=b)
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b)
    (ins : HasInternalInsert (rawMem E))
    (cases : (∃ len width roster bank x y negative,
        RawEqualityPathClash (rawMem E) omega (nums 0) (nums 1) (nums 2) yes no ctx
          len width roster bank x y negative) ∨
      ∃ label arity row row' input input' val val' bank,
        RawOrdinaryAtomicClash (rawMem E) omega (nums 0) (nums 1) (nums 2) yes no ctx
          label arity row row' input input' val val' bank) :
    ∃ cert,(DeltaFormula.rawAtomicClashCertificateF (n:=8) 0 1 2 3 4 5 6 7).realize
      (rawMem E) ![omega,nums 0,nums 1,nums 2,yes,no,ctx,cert] := by
  let R := rawMem E
  let fixed : Fin 7→ℕ := ![omega,nums 0,nums 1,nums 2,yes,no,ctx]
  let old : Fin 7→Fin 8 := ![0,1,2,3,4,5,6]
  have blocks {k : ℕ} (q : DeltaFormula (7+k)) (r : Fin k→ℕ)
      (check : q.realize R (Fin.append fixed r)) :
      ∃ cert,(DeltaFormula.bindPairedRawRegisterBlockF 0 k 0 7 old q).realize R
        ![omega,nums 0,nums 1,nums 2,yes,no,ctx,cert] := by
    obtain ⟨graph,values,cert,hCert,hGraph,hValues⟩ := H.actual_finite_raw_register_packet pair ins 0 r
    let v : Fin 8→ℕ := ![omega,nums 0,nums 1,nums 2,yes,no,ctx,cert]
    have env : v ∘ old=fixed := by
      funext i
      fin_cases i <;> rfl
    refine ⟨cert,(DeltaFormula.realize_bindPairedRawRegisterBlockF H ext 0 k 0 7 old q v rfl).mpr ?_⟩
    refine ⟨graph,values,r,hCert,fun i=>⟨(hValues _).mpr ⟨i,rfl⟩,hGraph.1 i⟩,?_⟩
    rwa [env]
  rcases cases with ⟨len,width,g,bank,x,y,noCert,h⟩ | ⟨l,k,p,q,g,h,v,w,bank,clash⟩
  · let r : Fin 7→ℕ := ![len,width,g,bank,x,y,noCert]
    have same : Fin.append fixed r=(![omega,nums 0,nums 1,nums 2,yes,no,ctx,
        len,width,g,bank,x,y,noCert] : Fin 14→ℕ) := by
      funext i
      fin_cases i <;> rfl
    have ready : DeltaFormula.rawEqualityPathClashMatrixF.realize R (Fin.append fixed r) := by
      rw [same]
      exact (DeltaFormula.realize_rawEqualityPathClashMatrixF R _).mpr h
    obtain ⟨cert,verified⟩ := blocks _ r ready
    exact ⟨cert,(DeltaFormula.realize_bOr R _ _ _).mpr (Or.inl verified)⟩
  · let r : Fin 9→ℕ := ![l,k,p,q,g,h,v,w,bank]
    have same : Fin.append fixed r=(![omega,nums 0,nums 1,nums 2,yes,no,ctx,
        l,k,p,q,g,h,v,w,bank] : Fin 16→ℕ) := by
      funext i
      fin_cases i <;> rfl
    have ready : DeltaFormula.rawOrdinaryAtomicClashMatrixF.realize R (Fin.append fixed r) := by
      rw [same]
      exact (DeltaFormula.realize_rawOrdinaryAtomicClashMatrixF R _).mpr clash
    obtain ⟨cert,verified⟩ := blocks _ r ready
    exact ⟨cert,(DeltaFormula.realize_bOr R _ _ _).mpr (Or.inr verified)⟩

namespace NamedRawFrontierCodec

/-- Two opposite ordinary atom rows and a finite bank of actual
coordinate equalities produce the literal congruence matrix. The two
input free widths may differ; only the actual relation arity agrees. -/
theorem actual_ordinary_atomic_clash_matrix
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega yes no ctx n m k l root root' : ℕ}
    (H : OmegaStandard E nums omega) (C : NamedRawFrontierCodec E nums yes no)
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b) (ins : HasInternalInsert (rawMem E))
    (s : Fin n→ℕ) (t : Fin m→ℕ) (e : Fin k→Fin n) (f : Fin k→Fin m)
    (stamp : TypedRawAtomTape (E:=E) nums root (nums 0) (nums (l+1)) e)
    (stamp' : TypedRawAtomTape (E:=E) nums root' (nums 0) (nums (l+1)) f)
    (inPos : rawMem E (C.row (true,⟨n,root,s⟩)) ctx)
    (inNeg : rawMem E (C.row (false,⟨m,root',t⟩)) ctx)
    (edges : ∀ i : Fin k,∃ cert,
      RawEqualityWitness (rawMem E) omega (nums 0) (nums 1) (nums 2) yes ctx cert
        (nums (s (e i))) (nums (t (f i)))) :
    ∃ input input' v v' bank,
      RawOrdinaryAtomicClash (rawMem E) omega (nums 0) (nums 1) (nums 2) yes no ctx
        (nums (l+1)) (nums k) (C.row (true,⟨n,root,s⟩)) (C.row (false,⟨m,root',t⟩))
        input input' v v' bank := by
  let R := rawMem E
  have allowed : RawBank.OriginalNumeralSymbol nums k (nums (l+1)) := Or.inl ⟨l,rfl⟩
  obtain ⟨g,v,p,rv⟩ := C.actual_atom_projection H pair ins s e stamp allowed
  obtain ⟨h,w,q,rw'⟩ := C.actual_atom_projection H pair ins t f stamp' allowed
  choose cert witness using edges
  have empty : ∀ x,¬R x (nums 0) := fun x hx=>Bool.false_ne_true ((H.1 x).symm.trans hx)
  obtain ⟨bank,read⟩ := actual_finite_member_set R (nums 0) empty ins cert
  have inside (x : ℕ) : R (nums x) omega := (H.2.2 _).mpr ⟨x,rfl⟩
  refine ⟨g,h,v,w,bank,inside (l+1),fun eq=>Nat.succ_ne_zero l (H.nat_injective eq),inside k,
    ⟨inPos,C.packet ⟨n,root,s⟩,C.row_exact _,p⟩,⟨inNeg,C.packet ⟨m,root',t⟩,C.row_exact _,q⟩,?_⟩
  intro idx hIdx
  obtain ⟨j,hj,rfl⟩ := H.member_nat_iff.mp hIdx
  let i : Fin k := ⟨j,hj⟩
  exact ⟨nums (s (e i)),nums (t (f i)),inside _,inside _,rv.1 i,rw'.1 i,
    Or.inr ⟨cert i,(read _).mpr ⟨i,rfl⟩,Or.inl (witness i)⟩⟩

end NamedRawFrontierCodec
end InvariantsUniversality.GregoryFragment.AdmissibleHenkin

#print axioms InvariantsUniversality.GregoryFragment.AdmissibleHenkin.actual_rawAtomicClashCertificate_exists
#print axioms InvariantsUniversality.GregoryFragment.AdmissibleHenkin.NamedRawFrontierCodec.actual_ordinary_atomic_clash_matrix
