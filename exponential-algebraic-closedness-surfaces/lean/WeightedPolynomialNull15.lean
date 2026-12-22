module
public import WeightedSheetArea15
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Topology.Algebra.MvPolynomial
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
namespace EAC.ResultI.Weighted15

/-- No proper complex algebraic locus has mass under any product of diffuse
coordinate laws; this includes measures on mixed real-complex slices, not just
full-dimensional complex Lebesgue measure. -/
theorem generic_polynomial_ae (n:ℕ) (ν:Fin n→Measure ℂ) [∀i,SigmaFinite (ν i)] [∀i,NullSingletonClass (ν i)]
    (p:MvPolynomial (Fin n) ℂ) (np:p≠0):
    ∀ᵐx ∂Measure.pi ν,MvPolynomial.eval x p≠0:=by
  induction n with
  | zero=>
    apply ae_of_all;intro x h;apply np
    apply MvPolynomial.funext
    intro y;rw [show y=x from Subsingleton.elim ..,h,map_zero]
  | succ n ih=>
    let q:Polynomial (MvPolynomial (Fin n) ℂ):=MvPolynomial.finSuccEquiv ℂ n p
    have nq:q≠0:=(map_ne_zero_iff _ (MvPolynomial.finSuccEquiv ℂ n).injective).mpr np
    have lead:q.leadingCoeff≠0:=Polynomial.leadingCoeff_ne_zero.mpr nq
    have ai:=ih (fun i=>ν i.succ) q.leadingCoeff lead
    let ev:ℂ × (Fin n→ℂ) →ℂ:=fun z=>MvPolynomial.eval (Fin.cons z.1 z.2) p
    have vc:Continuous ev:=by
      apply p.continuous_eval.comp
      apply continuous_pi;intro i;induction i using Fin.cases with
      | zero=>exact continuous_fst
      | succ i=>exact (continuous_apply i).comp continuous_snd
    have mv:MeasurableSet {z|ev z≠0}:=(isOpen_ne_fun vc continuous_const).measurableSet
    have a:∀ᵐx ∂Measure.pi (fun i=>ν i.succ),∀ᵐy ∂ν 0,ev (y,x)≠0:=by
      apply ai.mono;intro x hx
      let g:=q.map (MvPolynomial.eval x)
      have ng:g≠0:=by
        intro hz;apply hx
        have h:=congrArg (fun P:Polynomial ℂ=>P.coeff q.natDegree) hz
        simpa only [g,Polynomial.coeff_map,Polynomial.coeff_natDegree,Polynomial.coeff_zero] using h
      have nn:∀ᵐy ∂ν 0,¬g.IsRoot y:=by
        apply ae_iff.mpr
        simpa using (Polynomial.finite_setOfPred_isRoot ng).measure_zero (ν 0)
      exact nn.mono fun y hy=>by simpa [ev,MvPolynomial.eval_eq_eval_mv_eval',g,q,Polynomial.IsRoot] using hy
    have inn:∀ᵐz ∂(ν 0).prod (Measure.pi (fun i=>ν i.succ)),ev z≠0:=
      (Measure.ae_prod_iff_ae_ae mv).mpr ((Measure.ae_ae_comm mv).mpr a)
    let e:=(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1)=>ℂ) 0)
    have he:MeasurePreserving e (Measure.pi ν) ((ν 0).prod (Measure.pi fun i=>ν i.succ)):=measurePreserving_piFinSuccAbove ν 0
    have hmap:=he.symm.map_eq
    rw [←hmap,ae_map_iff he.symm.measurable.aemeasurable (isOpen_ne_fun p.continuous_eval continuous_const).measurableSet]
    filter_upwards [inn] with u hu
    simpa only [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Equiv.coe_fn_mk,Fin.insertNth_zero',ev] using hu
end EAC.ResultI.Weighted15
end
