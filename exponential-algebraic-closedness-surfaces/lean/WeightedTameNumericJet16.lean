module
public import WeightedNumericRows16
@[expose] public section
noncomputable section
open Set Filter Topology Polynomial Algebra AddMonoidAlgebra Matrix
open scoped Classical
namespace EAC.ResultI.Weighted15.Leaf16.Spread
open Count.HP.Path.Relative.Slab Clock Wronskian16 StrictCone
variable {R:Type}[CommRing R][IsDomain R][Algebra ℂ R]{b:ℕ}
variable {S K:Type}[CommRing S][IsDomain S][Field K]{g:S→+*K}
open Finset
theorem matrix_control {N:ℕ}(Q:∀v:K,Display g v)(A T:Matrix (Fin N) (Fin N) K):
    ∃guard:S,guard≠0 ∧∃M:ℕ,∃marks:Fin M→S×S,∀(σ:S→+*ℂ)(t:ℝ),1≤t→1/t≤‖σ guard‖→
      (∀i,‖σ (marks i).1‖≤t ∧ ‖σ (marks i).2‖≤t)→
      (∀i j,‖(Q (A i j)).read σ‖≤t^(M+2)) ∧ ∀i j,‖(Q (T i j)).read σ‖≤t^(M+2):=by
  classical
  let Z:Type:=(Fin N×Fin N)⊕(Fin N×Fin N)
  let e:=Fintype.equivFin Z
  let a:Z→K:=Sum.elim (fun ij=>A ij.1 ij.2) (fun ij=>T ij.1 ij.2)
  obtain ⟨h,ne,m,bb⟩:=finite_read_bound (a∘e.symm) Q
  refine ⟨h,ne,_,m,?_⟩;intro σ t tb hb caps
  have z(i:Z):‖(Q (a i)).read σ‖≤t^(Fintype.card Z+2):=by
    have v:=bb σ t tb hb caps (e i)
    change ‖(Q (a (e.symm (e i)))).read σ‖≤t^(Fintype.card Z+2) at v
    rw [e.symm_apply_apply i] at v;exact v
  exact ⟨fun i j=>z (.inl (i,j)),fun i j=>z (.inr (i,j))⟩

/-- Quantitative ordinary jets in the true Newton normalization whose largest
exponential term has unit amplitude. -/
theorem normalized_high {N:ℕ}(pos:0<N)(A T:Matrix (Fin N) (Fin N) ℂ)(nz:A.det≠0)
    (r:Fin N→ℂ)(f:ℂ→ℂ)(M:ℝ)(mp:0<M)(inv:∀i j,‖A⁻¹ i j‖≤M)(small:∀i j,‖T i j‖≤M)
    (eq:(fun i=>Complex.exp (r i)) ᵥ* A=(fun j:Fin N=>iteratedDeriv j.val f 0) ᵥ* T):
    ∃i₀:Fin N,(∀i,(r i).re≤(r i₀).re) ∧∃j:Fin N,
      1/(2*((N:ℝ)^2+1)*M^2)<
        ‖iteratedDeriv j.val (fun s=>(Real.exp (-(r i₀).re):ℂ)*f s) 0‖:=by
  classical
  obtain ⟨k,_,maxi⟩:=Finset.univ.exists_max_image (fun i=>(r i).re) (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp pos))
  let c:ℂ:=Real.exp (-(r k).re)
  let v(i):=c*Complex.exp (r i)
  let z(j:Fin N):=c*iteratedDeriv j.val f 0
  have row:(v ᵥ* A)=(z ᵥ* T):=by
    ext j
    change ∑i,(c*Complex.exp (r i))*A i j=∑i,(c*iteratedDeriv i.val f 0)*T i j
    simp_rw [mul_assoc];rw [←Finset.mul_sum,←Finset.mul_sum];exact congrArg (c*·) (congrFun eq j)
  have vk:‖v k‖=1:=by
    simp only [v,c,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Complex.norm_exp,←Real.exp_add,neg_add_cancel,Real.exp_zero]
  let η:ℝ:=1/(2*((N:ℝ)^2+1)*M^2)
  have big:(N:ℝ)^2*η*M*M<‖v k‖:=by
    rw [vk];unfold η
    have ne:0<2*((N:ℝ)^2+1)*M^2:=by positivity
    field_simp; nlinarith [sq_nonneg (N:ℝ),sq_pos_of_pos mp,mul_nonneg (sq_nonneg (N:ℝ)) (sq_nonneg M)]
  obtain ⟨j,jj⟩:=lower_of_invertible_jet A nz v T z row mp.le mp.le (by dsimp [η];positivity) inv small ⟨k,big⟩
  refine ⟨k,fun i=>maxi i (mem_univ _),j,?_⟩
  change η<‖iteratedDeriv j.val (c • f) 0‖
  rw [iteratedDeriv_const_smul_field];exact jj
end EAC.ResultI.Weighted15.Leaf16.Spread
end
