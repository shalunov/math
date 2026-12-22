module
public import WeightedRegularArea15
public import StrictAffineDegree14
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial Cardinal
open scoped Function ENNReal NNReal
namespace EAC.ResultI.Weighted15
open Return14

/-- Every actual polynomial projection of a d-dimensional affine set admits a
single uniform finite bound for all fibers on a principal open of the target;
no dominance assumption and no bound on exceptional fibers. -/
theorem generic_fibre_bound {n d:ℕ} (S:Set (Vec n)) (pr:ClosedPrime S) (up:¬AtLeast S id (d+1))
    (f:Fin d→MvPolynomial (Fin n) ℂ):
    ∃(G:MvPolynomial (Fin d) ℂ) (D:ℕ),G≠0 ∧ ∀y:Vec d,eval y G≠0→
      (S∩(fun x j=>eval x (f j)) ⁻¹' {y}).encard≤D:=by
  classical
  let R:=CoordRing S
  let z:Fin d→R:=fun j=>Ideal.Quotient.mk _ (f j)
  have rank:=coordinate_degree S pr up
  have ex (i:Fin n):∃P:MvPolynomial (Fin (d+1)) ℂ,P≠0 ∧
      aeval (Fin.cons (variableAt S i) z) P=0:=by
    by_contra! no
    have ai:AlgebraicIndependent ℂ (Fin.cons (variableAt S i) z):=
      algebraicIndependent_iff.mpr fun P h=>by by_contra neq;exact no P neq h
    have too:=ai.cardinalMk_le_trdeg.trans rank
    rw [Cardinal.mk_fin] at too
    have :d+1≤d:=by exact_mod_cast too
    omega
  choose P ne zero using ex
  let q (i:Fin n):=MvPolynomial.finSuccEquiv ℂ d (P i)
  have qn (i:Fin n):q i≠0:=by simpa only [q,map_ne_zero_iff _ (MvPolynomial.finSuccEquiv ℂ d).injective] using ne i
  let G:=∏i,(q i).leadingCoeff
  refine ⟨G,∏i,(q i).natDegree,Finset.prod_ne_zero_iff.mpr (fun i _=>Polynomial.leadingCoeff_ne_zero.mpr (qn i)),?_⟩
  intro y good
  let b (i:Fin n):Polynomial ℂ:=(q i).map (eval y)
  have bn (i:Fin n):b i≠0:=by
    have eq:=map_prod (eval y) (fun j:Fin n=>(q j).leadingCoeff) Finset.univ
    have nz:∏j,eval y (q j).leadingCoeff≠0:=by rwa [←eq]
    have lc:=Finset.prod_ne_zero_iff.mp nz i (Finset.mem_univ i)
    intro empty;apply lc
    simpa only [b,Polynomial.coeff_map,Polynomial.coeff_natDegree,Polynomial.coeff_zero]
      using congrArg (fun g:Polynomial ℂ=>g.coeff (q i).natDegree) empty
  let B i:Finset ℂ:=(b i).roots.toFinset
  have cap i:(B i).card≤(q i).natDegree:=(Multiset.toFinset_card_le (b i).roots).trans (q i).card_roots_map_le_natDegree
  have sub:S∩(fun x j=>eval x (f j)) ⁻¹' {y}⊆Set.pi univ (fun i=>(B i:Set ℂ)):=by
    intro x hx i _
    have yid:(fun j=>eval x (f j))=y:=hx.2
    have h:=congrArg (atPoint S x hx.1) (zero i)
    rw [MvPolynomial.comp_aeval_apply,map_zero] at h
    have cb:(atPoint S x hx.1) ∘ Fin.cons (variableAt S i) z=Fin.cons (x i) y:=by
      funext j;induction j using Fin.cases with
      | zero=>exact atPoint_var S x hx.1 i
      | succ j=>exact congrFun yid j
    change aeval ((atPoint S x hx.1) ∘ Fin.cons (variableAt S i) z) (P i)=0 at h
    rw [cb,aeval_eq_eval,eval_eq_eval_mv_eval'] at h
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (bn i)).mpr h)
  apply (Set.encard_mono sub).trans
  rw [Set.encard_pi_eq_prod_encard]
  simp only [Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast Finset.prod_le_prod' (fun i _=>cap i)
end EAC.ResultI.Weighted15
end
