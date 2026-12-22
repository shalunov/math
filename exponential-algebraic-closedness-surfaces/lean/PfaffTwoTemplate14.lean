module
public import PfaffOneLeaf14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff
open EAC.ResultI.Count.HP.Uniform Uniform.Generic14 Uniform.SurfaceCount Uniform.SurfaceSigns MvPolynomial
variable {I : Type} {n : ℕ}
abbrev ParamPoly (I : Type) (n:ℕ) := MvPolynomial (Fin n) (MvPolynomial I ℝ)
def specialise (q : I→ℝ) : ParamPoly I n →+* Poly n := MvPolynomial.map (eval q)
def readPoly (p : ParamPoly I n) (q : I→ℝ) (w : Space n) := eval w (specialise q p)
theorem read_term (p:ParamPoly I n) {α:Type} {U : Set (α→ℂ)} {q:α→I→ℝ} {w:α→Space n}
    (hq : V b U q) (hw : V b U w) : T b U (fun a=>readPoly p (q a) (w a)) := by
  induction p using MvPolynomial.induction_on with
  | C p => simpa only [readPoly,specialise,map_C,eval_C] using coeffExpr p hq
  | add p s hp hs => simpa only [readPoly,map_add,T,Complex.ofReal_add] using hp.add hs
  | mul_X p i hp => simpa only [readPoly,specialise,map_mul,map_X,eval_X,T,Complex.ofReal_mul] using hp.mul (hw i)
theorem read_graph (p:ParamPoly I n) : SliceGraph false (readPoly p) :=
  fun hq hw hy=>Uniform.eq (read_term p hq hw) hy

inductive TConstraint (I : Type) (n : ℕ)
  | polynomial : ParamPoly I n→TConstraint I n
  | leaf : Bool→ParamPoly I n→ParamPoly I n→TConstraint I n
namespace TConstraint
def instanceAt : TConstraint I n→(I→ℝ)→Constraint n
  | .polynomial p,q => .polynomial (specialise q p)
  | .leaf e u v,q => .leaf e (specialise q u) (specialise q v)
def row : TConstraint I n→Fin n→ParamPoly I n
  | .polynomial p,j => pderiv j p
  | .leaf e u v,j => if e then pderiv j v-v*pderiv j u else (1+u^2)*pderiv j v-pderiv j u
theorem row_at (p:TConstraint I n) (q:I→ℝ) (j) :
    specialise q (p.row j) = (p.instanceAt q).row j := by
  cases p with
  | polynomial p => exact pderiv_map.symm
  | leaf e u v=>cases e <;> simp [row,instanceAt,Constraint.row,specialise,pderiv_map]
end TConstraint
def contact (Q : Fin n→TConstraint I n) : ParamPoly I n := (Matrix.of fun j k=>(Q j).row k).det
theorem contact_at (Q : Fin n→TConstraint I n) (q : I→ℝ) :
    specialise q (contact Q)=jacobian (fun i=>(Q i).instanceAt q) := by
  rw [contact,RingHom.map_det]
  apply congrArg Matrix.det
  apply Matrix.ext;intro i j;exact (Q i).row_at q j
def firstSystem (e : Bool) (a b : ParamPoly I (n+2)) (P : Fin n→ParamPoly I (n+2)) :
    Fin (n+1)→TConstraint I (n+2) := Fin.cons (.leaf e a b) (fun i=>.polynomial (P i))
def system (e f : Bool) (a b u v : ParamPoly I (n+2)) (P : Fin n→ParamPoly I (n+2)) :
    Fin (n+2)→TConstraint I (n+2) := Fin.cons (.leaf f u v) (firstSystem e a b P)

/-- Two independent transcendental graph constraints with arbitrary cross-coupling
and an arbitrary number of auxiliary polynomial equations. Uniform in the real
coefficient parameters. No boundedness, triangularity, chart admission, or
univariate dependence is assumed. Only transverse solutions are counted. -/
theorem two_leaf_transverse [Fintype I] (e f : Bool) (a b u v : ParamPoly I (n+2))
    (P : Fin n→ParamPoly I (n+2)) :
    ∃K,∀q,Size (fun z =>
      (∀i,readPoly (P i) q z=0) ∧ readPoly b q z=value e (readPoly a q z) ∧
      readPoly v q z=value f (readPoly u q z) ∧ readPoly (contact (system e f a b u v P)) q z≠0) K := by
  let A := firstSystem e a b P
  let top : TConstraint I (n+2) := .leaf f u v
  let Q := system e f a b u v P
  let D (q:I→ℝ) := {z | (∀i,readPoly (P i) q z=0) ∧ readPoly (contact Q) q z≠0}
  have fmt : Format false D := by
    apply format_of;intro α U x w hx hw
    exact (Form.all _ (fun j=>Uniform.eq (read_term (P j) hx hw) (Uniform.c 0))).conj
      (Uniform.eq (read_term (contact Q) hx hw) (Uniform.c 0)).neg
  obtain ⟨K,H⟩ := one_leaf_pieces e fmt (read_graph a) (read_graph b)
  refine ⟨K,fun q=>?_⟩
  let rows := fun j=>(A j).instanceAt q
  let last := top.instanceAt q
  have det : specialise q (contact Q) = jacobian (Fin.cons last rows) := by
    rw [contact_at];apply congrArg jacobian
    funext i;cases i using Fin.cases <;> rfl
  have iff (z : Space (n+2)) : z∈regularCurve rows last ↔ z∈D q ∧ readPoly b q z=value e (readPoly a q z) := by
    constructor
    · rintro ⟨old,nz⟩
      exact ⟨⟨fun j=>old j.succ,show eval z (specialise q (contact Q))≠0 from det.symm ▸ nz⟩,old 0⟩
    rintro ⟨⟨p,nz⟩,leaf⟩
    refine ⟨?_,det ▸ nz⟩
    intro i;cases i using Fin.cases with
    | zero =>exact leaf
    | succ i=>exact p i
  have bound := transverse_count rows last (show PieceCover K (regularCurve rows last) from
    (Set.ext iff).symm ▸ H q)
  intro s hs;apply bound s
  intro z hz
  obtain ⟨p,g,h,k⟩ := hs z hz
  exact ⟨(iff z).mpr ⟨⟨p,k⟩,g⟩,h⟩
end EAC.ResultI.Count.HP.Local.Real14.Pfaff
end
