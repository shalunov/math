module
public import WeightedHeadJet15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ComplexConjugate
namespace EAC.ResultI.Weighted15.Fan
variable {n r:ℕ} {I J:Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

def mixedBank (A:I→Vec n→L[ℂ]ℂ) (B:J→Vec n→L[ℂ]ℂ) (p:Fin r→Normal14.BP n) (a b:I) (c d:J):Fin ((r+1)+1)→Normal14.BP n:=
  Fin.cons (linearPoly (A a-A b)) (Fin.cons (linearPoly (B c-B d)) p)
def mixedWeight (A:I→Vec n→L[ℂ]ℂ) (B:J→Vec n→L[ℂ]ℂ) (ε δ:ℝ) (x:Vec n) (a b:I) (c d:J):ℂ:=
  (pairWeight (imaginary A) ε x a b:ℂ)*(pairWeight (imaginary B) δ x c d:ℂ)/16

/-- Exact simultaneous expansion of both Newton walls into rank-one
positive Hermitian summands (or their polarized residual-row coefficients). -/
theorem mixed_jet (A:I→Vec n→L[ℂ]ℂ) (B:J→Vec n→L[ℂ]ℂ) {ε δ:ℝ} (ep:0<ε) (dp:0<δ)
    (p q:Fin r→Normal14.BP n) (g:Vec ((r+1)+1)→Vec n) (u:Vec ((r+1)+1)) (ag:AnalyticAt ℂ g u):
    (∑l,∑j,∑k,∑i,leviCoeff i j (wall A ε) (g u)*leviCoeff k l (wall B δ) (g u)*
        polyDet (doubleBank i k p) g u*conj (polyDet (doubleBank j l q) g u))=
    ∑c,∑d,∑a,∑b,mixedWeight A B ε δ (g u) a b c d*polyDet (mixedBank A B p a b c d) g u*
      conj (polyDet (mixedBank A B q a b c d) g u):=by
  let aij:=fun i j=>leviCoeff i j (wall A ε) (g u)
  let bkl:=fun k l=>leviCoeff k l (wall B δ) (g u)
  let W:=fun c d=>(pairWeight (imaginary B) δ (g u) c d:ℂ)/4
  let V:=fun a b=>(pairWeight (imaginary A) ε (g u) a b:ℂ)/4
  let U:=fun i k=>polyDet (doubleBank i k p) g u
  let H:=fun j l=>conj (polyDet (doubleBank j l q) g u)
  let RP:=fun c d i=>polyDet (residualBank (B c-B d) i p) g u
  let RQ:=fun c d j=>conj (polyDet (residualBank (B c-B d) j q) g u)
  have inner (i j): (∑k,∑l,aij i j*bkl k l*U i k*H j l)=∑c,∑d,aij i j*W c d*RP c d i*RQ c d j:=by
    have eq:=congrArg (fun x:ℂ=>aij i j*x) (jet_collapse B dp p q i j g u ag)
    simp only [Finset.mul_sum] at eq
    calc _=∑k,∑l,aij i j*(bkl k l*U i k*H j l):=by apply Finset.sum_congr rfl;intro k _;apply Finset.sum_congr rfl;intro l _;ring
         _= _:=eq.trans (Finset.sum_congr rfl fun c _=>Finset.sum_congr rfl fun d _=>by dsimp only [W,RP,RQ];ring)
  change (∑l,∑j,∑k,∑i,aij i j*bkl k l*U i k*H j l)=_
  rw [reorder_levi];simp_rw [inner]
  rw [swap_blocks];apply Finset.sum_congr rfl;intro c _;apply Finset.sum_congr rfl;intro d _
  rw [Finset.sum_comm (s:=Finset.univ (α:=Fin n))]
  have eq:=congrArg (fun x:ℂ=>W c d*x) (residual_head_jet A (B c-B d) ep p q g u ag)
  simp only [Finset.mul_sum] at eq
  calc _=∑i,∑j,W c d*(aij i j*RP c d i*RQ c d j):=by apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _;ring
       _=_:=eq.trans (Finset.sum_congr rfl fun a _=>Finset.sum_congr rfl fun b _=>by dsimp only [mixedWeight,mixedBank,W];ring)
end EAC.ResultI.Weighted15.Fan
end
