module
public import StrictGenericKummer16
public import StrictCharacterInput14
@[expose] public section
noncomputable section
open Set Filter Topology MvPolynomial
open scoped Classical
namespace EAC.ResultI.Toric16.Kummer
open Normal14 StrictCone
variable {d n:ℕ} {K:Type} [Field K] [Algebra ℂ K] {W:Set (Point n)}
  {q:(Point n→ℂ)→ₐ[ℂ]K}

/-- A partial complex place on the generic field preserves every polynomial
equation of a prescribed tuple of observables simultaneously. -/
theorem poly_trace {ι:Type} (hq:Generic W q) (v:Point n→ι→ℂ) (T:Subalgebra ℂ K)
    (ω:T→ₐ[ℂ]ℂ) (z:ι→T) (hz:∀i,(z i:K)=q (fun p=>v p i))
    {f:(ι→ℂ)→ℂ} (pf:Poly f) (zero:∀w∈W,f (v w)=0): f (fun i=>ω (z i))=0:=by
  obtain ⟨P,e⟩:=as_polynomial pf
  have h:=hq.1 _ (fun w hw=>(e (v w)).symm.trans (zero w hw))
  rw [q_eval q v] at h
  have z0:aeval z P=0:=by
    apply Subtype.ext
    have co:T.val (aeval z P)=aeval (fun i=>q (fun p=>v p i)) P:=by
      rw [comp_aeval_apply,show (fun i=>T.val (z i))=_ from _root_.funext hz]
    exact co.trans h
  have rem:ω (aeval z P)=eval (fun i=>ω (z i)) P:=comp_aeval_apply _ _ _
  rw [e,←rem,z0,map_zero]

theorem eval_vertical [Algebra (BP d) K] [IsScalarTower ℂ (BP d) K] (s:K) (b:Fin d→K)
    (eq:∀j,algebraMap (BP d) K (X j)=b j) (P:MvPolynomial (Fin (d+1)) ℂ):
    Polynomial.aeval s (finSuccEquiv ℂ d P)=aeval (Fin.cons s b) P:=by
  induction P using MvPolynomial.induction_on with
  | C a =>
    change Polynomial.aeval s ((finSuccEquiv ℂ d) (algebraMap ℂ _ a))=_
    rw [AlgEquiv.commutes];change Polynomial.aeval s (Polynomial.C (algebraMap ℂ (BP d) a))=_;rw [Polynomial.aeval_C]
    exact (IsScalarTower.algebraMap_apply ℂ (BP d) K a).symm.trans (aeval_C _ _).symm
  | add p p' h h' => simp only [map_add,h,h']
  | mul_X p i h =>
    rw [map_mul,map_mul,map_mul,h,aeval_X]
    congr 1
    cases i using Fin.cases with
    | zero => rw [finSuccEquiv_X_zero,Polynomial.aeval_X];rfl
    | succ j => rw [finSuccEquiv_X_succ,Polynomial.aeval_C,eq];rfl

/-- The actual generic toric coordinates are algebraic over any full-dimensional
dominant Laurent character projection, via nonzero true graph eliminants. -/
theorem generic_alg [Algebra (BP d) K] [IsScalarTower ℂ (BP d) K]
    (hc:ClosedG W) (hi:Irred W) (hd:¬AtLeast W Prod.snd (d+1)) (A:Rows d n)
    (hq:Generic W q) (base:∀j,algebraMap (BP d) K (X j)=q (fun p=>monMap A p.2 j))
    (i:Fin n):IsAlgebraic (BP d) (q (fun p=>p.2 i)):=by
  obtain ⟨P,np,van⟩:=character_graph_eliminant hc hi hd A i
  let z (p:Point n):Vec (d+1):=Fin.cons (p.2 i) (monMap A p.2)
  have e:=hq.1 _ van
  change q (fun p=>eval (z p) P)=0 at e
  rw [q_eval q z] at e
  refine ⟨finSuccEquiv ℂ d P,(finSuccEquiv ℂ d).injective.ne (by simpa using np),?_⟩
  rw [eval_vertical _ _ base]
  convert e using 3
  funext j;cases j using Fin.cases <;> rfl

end EAC.ResultI.Toric16.Kummer
end
