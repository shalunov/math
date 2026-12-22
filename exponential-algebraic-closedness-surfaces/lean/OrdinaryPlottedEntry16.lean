module
public import OrdinaryMatrixAction16
public import WeightedPolarRows15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ENNReal ContDiff ComplexConjugate
namespace EAC.ResultI.StrictCone.Newton16
open Weighted15 Fan EAC.Tropical Ordinary16 Toric16.General16 Normal14
variable {p n d e:ℕ} {W:Set (Point (n+1))} {L:Layout W d}
def Catalogue.matrixField (C:Catalogue L)(A:Rows 2 (n+1))(R:Branch p (n+1))(ε:ℝ):FourField p:=
  ordinaryFour C (rowMap (A 0)) (rowMap (A 1)) (nrKernel ε) (fullKernel (n+1) ε) R
theorem matrixField_smooth (C:Catalogue L)(m:Model W e)(A:Rows 2 (n+1))(R:Branch p (n+1)){ε:ℝ}(ep:0<ε)(a b c d:Fin p):
    Smooth (C.matrixField A R ε a b c d):=by
  apply read_smooth;apply mollified_smooth C m _ _ _ ((nrKernel_smooth ε).differentiable (by simp)) _ (fullKernel_compact _ ep) (fullKernel_smooth ..)
theorem matrixField_reflect (C:Catalogue L)(m:Model W e)(A:Rows 2 (n+1))(R:Branch p (n+1)){ε:ℝ}(ep:0<ε)(k a l b:Fin p)(y:Vec p):
    C.matrixField A R ε k a l b y=(C.smoothHard (rowMap (A 0)) (rowMap (A 1))
      (column R b) (column R l) (column R a) (column R k) ε (R (imRead p y)):ℝ):=by
  unfold Catalogue.matrixField ordinaryFour fanField readField
  rw [←C.smoothHard_eq_mollified _ _ _ _ _ _ ep,C.smoothHard_eq m _ _ _ _ _ _ ep,C.smoothHard_eq m _ _ _ _ _ _ ep]
  congr 1;apply Finset.sum_congr rfl;intro i _
  unfold pieceBlade; simp only [stripBlade_eq,detPair];ring
theorem coordinatePoly (i:Fin p):Fan.linearPoly (projRow i)=X i:=by
  simp [linearPoly,proj_axis_eq,apply_ite,ite_mul]
theorem frame_sum {S:Set (Vec p)}{π:Vec p→Vec 3}{ι M:Type*}[Fintype ι][AddCommMonoid M]
    (Z:ι→(Vec 3→Vec p)→Vec 3→M)(u:Vec 3):
    frameTrace S π (fun g v=>∑i,Z i g v) u=∑i,frameTrace S π (Z i) u:=by
  by_cases h:Nonempty (FiberFrame S π u)
  · simp only [frameTrace,dif_pos h];exact Finset.sum_comm
  · simp [frameTrace,h]
def entrySlot (C:Catalogue L)(A:Rows 2 (n+1))(R:Branch p (n+1))(ε:ℝ)(i j:Fin p)(f:Vec p→ℂ)(s t:PairIx p):=
  coeffForm (fun y=>f y*C.matrixField A R ε s.2 s.1 t.2 t.1 y) (triBank i s.2 s.1) (triBank j t.2 t.1)
theorem entry_chart (C:Catalogue L)(m:Model W e)(A:Rows 2 (n+1))(R:Branch p (n+1)){ε:ℝ}(ep:0<ε)(i j:Fin p)(f:Vec p→ℂ)
    (g:Vec 3→Vec p)(u:Vec 3)(ag:AnalyticAt ℂ g u):
    f (g u)*liftedAction C A R ε (projRow i) (projRow j) g u=∑t:PairIx p,∑s:PairIx p,entrySlot C A R ε i j f s t g u:=by
  unfold liftedAction chartAction;simp only [Finset.mul_sum];rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro t _;apply Finset.sum_congr rfl;intro s _
  unfold entrySlot coeffForm detEntry oneRow
  rw [coordinatePoly,coordinatePoly];dsimp only
  rw [matrixField_reflect C m A R ep s.2 s.1 t.2 t.1 (g u)]
  change _= _*polyDet (triBank i s.2 s.1) g u*conj (polyDet (triBank j t.2 t.1) g u)
  rw [triDet_flip i s.2 s.1 g u ag,triDet_flip j t.2 t.1 g u ag,map_neg];dsimp only [triBank];ring
theorem gram_entry {S:Set (Vec p)}(pr:ClosedPrime S)(up:¬AtLeast S id 4)(π:Vec p→Vec 3)
    (C:Catalogue L)(m:Model W e)(A:Rows 2 (n+1))(R:Branch p (n+1)){ε:ℝ}(ep:0<ε)(i j:Fin p)(f:Vec p→ℂ)(fc:Continuous f)(fk:HasCompactSupport f):
    Integrable (plottedTest (S:=S) π C A R ε (projRow i) (projRow j) f) volume ∧
    (∫u,plottedTest (S:=S) π C A R ε (projRow i) (projRow j) f u)=fourEntry S π (C.matrixField A R ε) i j f:=by
  let E:=entrySlot C A R ε i j f
  have eq:plottedTest (S:=S) π C A R ε (projRow i) (projRow j) f=fun u=>∑t:PairIx p,∑s:PairIx p,frameTrace S π (E s t) u:=by
    funext u;by_cases h:Nonempty (FiberFrame S π u)
    · simp only [plottedTest,frameTrace,dif_pos h,entry_chart C m A R ep i j f _ _ ((Classical.choice h).good.self_of_nhds.1 _)]
      rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro t _;exact Finset.sum_comm
    · simp [plottedTest,frameTrace,h]
  have int (s t:PairIx p):Integrable (frameTrace S π (E s t)) volume:=
    coeffForm_integrable S pr up π _ _ _ (fc.mul (matrixField_smooth C m A R ep ..).continuous) fk.mul_right
  rw [eq];refine ⟨integrable_finsetSum _ (fun t _=>integrable_finsetSum _ (fun s _=>int s t)),?_⟩
  rw [integral_finsetSum _ (fun t _=>integrable_finsetSum _ (fun s _=>int s t))]
  have sumint (t:PairIx p):(∫u,∑s:PairIx p,frameTrace S π (E s t) u)=∑s:PairIx p,∫u,frameTrace S π (E s t) u:=integral_finsetSum _ (fun s _=>int s t)
  calc _=∑t:PairIx p,∑s:PairIx p,∫u,frameTrace S π (E s t) u:=Finset.sum_congr rfl (fun t _=>sumint t)
       _=_:=by simp only [Fintype.sum_prod_type,fourEntry,cycleCoeff,E,entrySlot]
end EAC.ResultI.StrictCone.Newton16
end
