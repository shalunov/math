module

public import SKRealSpectralStrong
public import SKFockCompactCoupled

@[expose] public section


noncomputable section
open Set Filter
open scoped InnerProductSpace lp

namespace SK.PhysicalRenewal.Mehl

variable {I E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem actual_energy_coeff {A : E →ₗ.[ℝ] E} (hA : A.IsFormalAdjoint A)
    (b : HilbertBasis I ℝ E) (ell : I→ℝ)
    (hb : ∀ i, ∃ x : A.domain, (x:E)=b i ∧ A x=ell i • b i) (x : A.domain) (i : I) :
    b.repr (A x) i = ell i*b.repr (x:E) i := by
  obtain ⟨y,hy,hay⟩ := hb i
  rw [b.repr_apply_apply,b.repr_apply_apply,←hy,←hA y x,hay,real_inner_smul_left,hy]

/-- A frame whose individual weighted coefficients already represent a
Hilbert vector gives membership in the original partial operator domain,
via the genuine bounded inverse of that same operator. -/
theorem domain_of_weighted_coeff {A : E →ₗ.[ℝ] E} (S : SKFock.CompactRealResolvent A)
    (hA : A.IsFormalAdjoint A) (b : HilbertBasis I ℝ E) (ell : I→ℝ)
    (hb : ∀ i, ∃ x : A.domain, (x:E)=b i ∧ A x=ell i • b i) {u v : E}
    (huv : ∀ i, b.repr v i = ell i*b.repr u i) :
    ∃ x : A.domain, (x:E)=u ∧ A x=v := by
  let x := S.intoDomain (v+S.R • u)
  have hxi (i : I) : (ell i+S.R)*b.repr (x:E) i = (ell i+S.R)*b.repr u i := by
    have hx := congrArg (fun w : E => b.repr w i) (S.right_inverse (v+S.R • u))
    change b.repr (A x+S.R • (x:E)) i = b.repr (v+S.R • u) i at hx
    rw [map_add,map_add,lp.coeFn_add,lp.coeFn_add,Pi.add_apply,Pi.add_apply,map_smul,map_smul,
      lp.coeFn_smul,lp.coeFn_smul,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
      actual_energy_coeff hA b ell hb,huv] at hx
    simpa only [add_mul] using hx
  have hne (i : I) : ell i+S.R≠0 := by
    intro hz
    obtain ⟨y,hy,hay⟩ := hb i
    have hzero : A y+S.R • (y:E)=0 := by
      rw [hy,hay,←add_smul,hz,zero_smul]
    have ht := S.left_inverse y
    rw [hzero,map_zero,hy] at ht
    have hn := b.orthonormal.norm_eq_one i
    rw [←ht,norm_zero] at hn
    norm_num at hn
  have hx : (x:E)=u := by
    apply b.repr.injective
    apply lp.ext
    funext i
    exact mul_left_cancel₀ (hne i) (hxi i)
  refine ⟨x,hx,?_⟩
  have h := S.right_inverse (v+S.R • u)
  change A x+S.R • (x:E)=v+S.R • u at h
  rw [hx] at h
  exact add_right_cancel h

/-- Exact preservation of the original closed Hamiltonian domain by its
strong positive-time heat, and true commutation on that domain. -/
theorem spectralOrbit_preserves_domain {A : E →ₗ.[ℝ] E} (S : SKFock.CompactRealResolvent A)
    (hA : A.IsFormalAdjoint A) (b : HilbertBasis I ℝ E) (ell : I→ℝ)
    (hb : ∀ i, ∃ x : A.domain, (x:E)=b i ∧ A x=ell i • b i)
    {C : ℝ} (hC : ∀ i,-C≤ell i) (s : ℝ) (x : A.domain) :
    ∃ y : A.domain, (y:E)=spectralOrbit b ell hC s (x:E) ∧
      A y=spectralOrbit b ell hC s (A x) := by
  apply domain_of_weighted_coeff S hA b ell hb
  intro i
  rw [spectralOrbit_repr,spectralOrbit_repr,actual_energy_coeff hA b ell hb]
  ring

#print axioms domain_of_weighted_coeff
#print axioms spectralOrbit_preserves_domain

end SK.PhysicalRenewal.Mehl
