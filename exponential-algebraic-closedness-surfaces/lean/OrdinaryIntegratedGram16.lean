module
public import OrdinaryGramFrame16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ENNReal ComplexConjugate
namespace EAC.ResultI.StrictCone.Newton16
open Weighted15 EAC.Tropical Ordinary16 Toric16.General16 Normal14
private theorem cast_map (v:ℝ):algebraMap ℝ ℂ v=(v:ℂ):=rfl
variable {p n d e:ℕ} {W:Set (Point n)} {L:Layout W d}
theorem gram_frame_complex {S:Set (Vec n)}{π:Vec n→Vec d}
    (B:TraceBank S π)(D:(Vec d→Vec n)→Vec d→ℝ≥0∞)
    (loc:∀u f g,f=ᶠ[𝓝 u]g→D f u=D g u)
    (me:∀(Z:TraceBank S π) i j,AEMeasurable (D (Z.g i j)) (volume.restrict (Z.part i)))
    (fin:∀g u,D g u≠⊤)(f:Vec n→ℂ)(fc:Continuous f)(fi:Integrable f (B.graphMeasure D)):
    Integrable (weightedFrame S π D f) volume ∧
    (∫u,weightedFrame S π D f u)=(∫x,f x ∂B.graphMeasure D):=by
  let P:=fun x=>(f x).re
  let N:=fun x=>(f x).im
  have hp:=gram_frame_real B D loc me fin P (Complex.continuous_re.comp fc) fi.re
  have hn:=gram_frame_real B D loc me fin N (Complex.continuous_im.comp fc) fi.im
  have eq:weightedFrame S π D f=fun u=>((weightedFrame S π D P u:ℝ):ℂ)+((weightedFrame S π D N u:ℝ):ℂ)*Complex.I:=by
    funext u;by_cases h:Nonempty (FiberFrame S π u)
    · simp only [weightedFrame,frameTrace,dif_pos h,Algebra.algebraMap_self_apply,cast_map,Complex.ofReal_sum,Complex.ofReal_mul,Finset.sum_mul,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl;intro j _
      dsimp only [P,N];linear_combination (algebraMap ℝ ℂ (D _ u).toReal) * (Complex.re_add_im (f ((Classical.choice h).g j u))).symm
    · simp [weightedFrame,frameTrace,h]
  rw [eq];refine ⟨hp.1.ofReal.add (hn.1.ofReal.mul_const _),?_⟩
  rw [integral_add hp.1.ofReal (hn.1.ofReal.mul_const _),integral_mul_const,integral_complex_ofReal,integral_complex_ofReal,hp.2,hn.2,show (∫x,P x ∂B.graphMeasure D)=(∫x,f x ∂B.graphMeasure D).re from integral_re fi,show (∫x,N x ∂B.graphMeasure D)=(∫x,f x ∂B.graphMeasure D).im from integral_im fi,Complex.re_add_im]
def measureRow {S:Set (Vec p)}{π:Vec p→L[ℂ]Vec 3}(C:Catalogue L)(A:Rows 2 n)(R:Branch p n)
    (B:TraceBank S π)(ε:ℝ)(r:Vec p→L[ℂ]ℂ):Measure (Vec p):=
  C.component B (commonQ C A) (phase R) (cellFrame A C R r) ε
def plottedTest {S:Set (Vec p)}(π:Vec p→Vec 3)(C:Catalogue L)(A:Rows 2 n)(R:Branch p n)(ε:ℝ)(r q:Vec p→L[ℂ]ℂ)(f:Vec p→ℂ):Vec 3→ℂ:=
  frameTrace S π (fun g u=>f (g u)*liftedAction C A R ε r q g u)
theorem gram_measure {S:Set (Vec p)}{π:Vec p→L[ℂ]Vec 3}(pr:ClosedPrime S)(dim:¬AtLeast S id 4)
    (C:Catalogue L)(m:Model W e)(A:Rows 2 n)(R:Branch p n)(B:TraceBank S π){ε:ℝ}(ep:0<ε)(r:Vec p→L[ℂ]ℂ)
    (f:Vec p→ℂ)(fc:Continuous f)(fk:HasCompactSupport f):
    Integrable (plottedTest (S:=S) π C A R ε r r f) volume ∧
    (∫u,plottedTest (S:=S) π C A R ε r r f u)=4*∫x,f x ∂measureRow C A R B ε r:=by
  let J:=Occupied C.occ
  let D:=fun i:J=>C.cylinderDensity i (commonQ C A i) (phase R) (cellFrame A C R r i) ε
  have mass (i:J):IsFiniteMeasureOnCompacts (B.graphMeasure (D i)):=by
    constructor;intro K kc
    obtain ⟨c,fin,bd⟩:=C.actual_local_mass i (commonQ C A i) pr dim B (phase R) (cellFrame A C R r i) (frame_normal R A C i r) K kc
    exact (bd ε ep).trans_lt fin.lt_top
  have fi(i:J):Integrable f (B.graphMeasure (D i)):=by
    letI:=mass i
    exact fc.integrable_of_hasCompactSupport fk
  have z (i:J):=gram_frame_complex B (D i) (C.cylinderDensity_local i _ _ _ ε) (C.cylinderDensity_meas i _ _ _ ε)
     (fun g v=>ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top (by exact ENNReal.ofReal_ne_top))) f fc (fi i)
  have eq:plottedTest (S:=S) π C A R ε r r f=fun u=>4*∑i:J,weightedFrame S π (D i) f u:=by
    funext u;by_cases h:Nonempty (FiberFrame S π u)
    · simp only [plottedTest,weightedFrame,frameTrace,dif_pos h,cast_map]
      rw [Finset.sum_comm]
      rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro k _
      rw [liftedAction_diagonal C m A R ep r _ _ ((Classical.choice h).good.self_of_nhds.1 k)]
      dsimp only [D];rw [←Finset.mul_sum];ring
    · simp [plottedTest,weightedFrame,frameTrace,h]
  rw [eq];have ii:=integrable_finsetSum Finset.univ (fun (i:J) _=>(z i).1)
  refine ⟨ii.const_mul _,?_⟩
  rw [integral_const_mul,integral_finsetSum _ (fun (i:J) _=>(z i).1),measureRow,Catalogue.component,integral_finsetSum_measure (fun (i:J) _=>fi i)]
  simp only [(z _).2]
end EAC.ResultI.StrictCone.Newton16
end
