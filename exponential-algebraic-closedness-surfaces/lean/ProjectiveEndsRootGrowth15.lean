module
public import ProjectiveEndsRootLabels15
public import Mathlib.Analysis.Polynomial.CauchyBound
@[expose] public section
noncomputable section
open Set Polynomial Filter Topology
open scoped Classical NNReal
namespace EAC.ResultI.Pivot15.Ends
open StrictCone
def rad {n:ℕ} (u:Vec n):ℝ≥0:=1+‖u‖₊
def Grows {n:ℕ} (f:Vec n→ℝ≥0):Prop:=
  ∃d:ℕ, ∃M:ℝ≥0, ∀u,f u≤M*rad u^d
theorem rad_one {n:ℕ} (u:Vec n):1≤rad u:=by simp [rad]
theorem Grows.const {n:ℕ} (M:ℝ≥0):Grows (fun _:Vec n=>M):=⟨0,M,by simp⟩
theorem Grows.dom {n:ℕ} {f g:Vec n→ℝ≥0} (hg:Grows g) (le:∀u,f u≤g u):Grows f:=by
  obtain ⟨d,M,b⟩:=hg;exact ⟨d,M,fun u=>(le u).trans (b u)⟩
theorem Grows.add {n:ℕ} {f g:Vec n→ℝ≥0} (hf:Grows f) (hg:Grows g):
    Grows (fun u=>f u+g u):=by
  obtain ⟨d,M,h⟩:=hf;obtain ⟨e,N,k⟩:=hg
  refine ⟨max d e,M+N,fun u=>?_⟩;rw [add_mul]
  exact add_le_add ((h u).trans (mul_le_mul_right (pow_le_pow_right₀ (rad_one u) (le_max_left ..)) _))
    ((k u).trans (mul_le_mul_right (pow_le_pow_right₀ (rad_one u) (le_max_right ..)) _))
theorem Grows.mul {n:ℕ} {f g:Vec n→ℝ≥0} (hf:Grows f) (hg:Grows g):
    Grows (fun u=>f u*g u):=by
  obtain ⟨d,M,h⟩:=hf;obtain ⟨e,N,k⟩:=hg
  refine ⟨d+e,M*N,fun u=>?_⟩
  calc
    _ ≤ (M*rad u^d)*(N*rad u^e):=mul_le_mul' (h u) (k u)
    _ = _:=by rw [pow_add];ring
theorem Grows.pow {n:ℕ} {f:Vec n→ℝ≥0} (hf:Grows f) (e:ℕ):Grows (fun u=>f u^e):=by
  induction e with
  | zero=>simpa using Grows.const (n:=n) 1
  | succ e ih=>simpa only [pow_succ] using ih.mul hf
theorem Grows.sum {n:ℕ} {J:Type} [DecidableEq J] (s:Finset J) (f:J→Vec n→ℝ≥0) (h:∀j,Grows (f j)):
    Grows (fun u=>∑j∈s,f j u):=by
  induction s using Finset.induction_on with
  | empty=>simpa using Grows.const (n:=n) 0
  | @insert i s hi ih=>simpa [hi] using (h i).add ih
theorem poly_grows {n:ℕ} {f:Vec n→ℂ} (p:Poly f):Grows (fun u=>‖f u‖₊):=by
  induction p with
  | c a=>exact Grows.const _
  | x i=>
    refine ⟨1,1,fun u=>?_⟩;simp only [one_mul,pow_one]
    exact (nnnorm_le_pi_nnnorm u i).trans (by simp [rad])
  | add _ _ ih ij=>exact (ih.add ij).dom (fun u=>nnnorm_add_le ..)
  | mul _ _ ih ij=>simpa only [nnnorm_mul] using ih.mul ij

def rootBound (P:Polynomial BasePoly) (u:Vec 2):ℝ≥0:=
  (∑j∈Finset.range P.natDegree,‖MvPolynomial.eval u (P.coeff j)‖₊)+1
theorem rootBound_grows (P:Polynomial BasePoly):Grows (rootBound P):=
  (Grows.sum _ _ (fun j=>poly_grows (poly_eval (P.coeff j)))).add (Grows.const 1)
theorem root_le (P:Polynomial BasePoly) (mon:P.Monic) (u:Vec 2) (z:ℂ)
    (r:(specializeAt P u).eval z=0):‖z‖₊≤rootBound P u:=by
  let q:=specializeAt P u
  have monq:q.Monic:=mon.map _
  have deg:q.natDegree=P.natDegree:=mon.natDegree_map _
  apply (Polynomial.IsRoot.norm_lt_cauchyBound monq.ne_zero r).le.trans
  unfold Polynomial.cauchyBound rootBound
  rw [deg,monq.leadingCoeff,nnnorm_one,div_one]
  apply add_le_add_left;apply Finset.sup_le
  intro j hj
  change ‖(P.map _).coeff j‖₊ ≤ _
  rw [Polynomial.coeff_map]
  exact Finset.single_le_sum (f:=fun i=>‖MvPolynomial.eval u (P.coeff i)‖₊) (by simp) hj

theorem factor_grows (P:Polynomial BasePoly) (mon:P.Monic) (A:Set (Vec 2 × ℂ)) (T:ℂ):
    Grows (fun u=>‖factorVal P A T u‖₊):=by
  classical
  apply (((Grows.const ‖T‖₊).add (rootBound_grows P)).pow P.natDegree).dom
  intro u
  let S:=selected P A u
  have sz:S.card≤P.natDegree:=(Finset.card_filter_le ..).trans ((Multiset.toFinset_card_le _).trans
    ((specializeAt P u).card_roots'.trans (mon.natDegree_map _).le))
  have one:1≤‖T‖₊+rootBound P u:=by unfold rootBound;simp [←add_assoc]
  change ‖∏t∈S,(T-t)‖₊≤_
  rw [nnnorm_prod]
  refine (Finset.prod_le_pow_card S _ _ ?_).trans (pow_le_pow_right₀ one sz)
  intro t ht
  have hmem:=Finset.mem_filter.mp (show t∈((specializeAt P u).roots.toFinset).filter _ from ht)
  exact (nnnorm_sub_le ..).trans (add_le_add_right (root_le _ mon _ t ((mem_roots (mon.map _).ne_zero).mp (Multiset.mem_toFinset.mp hmem.1))) _)
end EAC.ResultI.Pivot15.Ends
end
