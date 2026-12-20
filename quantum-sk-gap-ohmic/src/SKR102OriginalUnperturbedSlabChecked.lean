module

public import SKR102SpinBathBlockWeyl
public import SKR102OriginalLabeledSpinOperator
public import SKR102FixedLabeledOscillatorWord
public import SKR102MixedSlabTraceBound
public import SKFockOperatorGate

@[expose] public section


-- Source part SKR102OriginalUnperturbedSlabBasis

noncomputable section
open Set Micro Finset
open scoped InnerProductSpace ENNReal lp BigOperators Classical
namespace SK.PhysicalRenewal.Mehl

variable {n : ℕ} {J : Type*} [Fintype J]

/-- Literal signed coefficient of the physical number operator and
linear oscillator force in the frozen spin sector x. -/
def r102OriginalSectorCoupling (g : J→ℝ) (site : J→Fin n) (x : Cube n) : J→ℝ :=
  fun j=>physicalSpinSign (x (site j))*g j

omit [Fintype J] in
theorem r102_original_sector_force (Ω g : J→ℝ) (site : J→Fin n) (x : Cube n) :
    physicalSpinForce Ω (r102OriginalSectorCoupling g site x) false =
      r102SiteForce Ω g site x := by
  funext j
  change -physicalSpinSign false*(physicalSpinSign (x (site j))*g j)*Real.sqrt (2*Ω j)=
    -physicalSpinSign (x (site j))*g j*Real.sqrt (2*Ω j)
  rw [show physicalSpinSign false=1 from rfl]
  ring

theorem r102_original_sector_elastic (Ω g : J→ℝ) (site : J→Fin n) (x : Cube n) :
    physicalElastic Ω (r102OriginalSectorCoupling g site x)=physicalElastic Ω g := by
  unfold physicalElastic
  apply Finset.sum_congr rfl
  intro j _
  have hu : (physicalSpinSign (x (site j)))^2=1 := by
    cases x (site j) <;> norm_num [physicalSpinSign]
  rw [r102OriginalSectorCoupling,mul_pow,hu,one_mul]

/-- Spin-independent elastic shift of the normal-ordered Hamiltonian.
No zero-point oscillator energy is reinserted. -/
def r102OriginalSlabOffset (Ω g : J→ℝ) (E : Cube n→ℝ) (x : Cube n) : ℝ :=
  E x-physicalElastic Ω g

/-- A concrete common lower-offset constant valid for every spin block.
It does not depend on the occupation or the subdivision of a slab. -/
def r102OriginalSlabBound (Ω g : J→ℝ) (E : Cube n→ℝ) : ℝ :=
  physicalElastic Ω g+∑ x,|E x|

theorem r102_original_slab_bound_nonneg {Ω : J→ℝ} (hΩ : ∀j,0<Ω j)
    (g : J→ℝ) (E : Cube n→ℝ) : 0≤r102OriginalSlabBound Ω g E := by
  apply add_nonneg
  · exact Finset.sum_nonneg fun j _=>div_nonneg (sq_nonneg _) (hΩ j).le
  · exact Finset.sum_nonneg fun _ _=>abs_nonneg _

theorem r102_original_slab_offset_floor (Ω g : J→ℝ) (E : Cube n→ℝ) (x : Cube n) :
    -r102OriginalSlabBound Ω g E≤r102OriginalSlabOffset Ω g E x := by
  have hx : |E x|≤∑ y,|E y| :=
    Finset.single_le_sum (f:=fun y=>|E y|) (fun y _=>abs_nonneg _) (Finset.mem_univ x)
  have h := neg_abs_le (E x)
  unfold r102OriginalSlabBound r102OriginalSlabOffset
  linarith only [hx,h]

/-- This is a different Weyl displacement in each original spin sector,
on the common Hilbert space, not a single shared diagonalizing change
of basis of the two different slabs. -/
def r102OriginalSlabSectorWeyl (Ω g : J→ℝ) (site : J→Fin n) (x : Cube n) :
    FiniteBathFock J ≃ₗᵢ[ℝ] FiniteBathFock J :=
  fockWeyl (physicalSpinShift Ω (r102OriginalSectorCoupling g site x) false)

def r102OriginalUnperturbedSlabBasis (Ω g : J→ℝ) (site : J→Fin n) :
    HilbertBasis (R102SpinOccupation n J) ℝ (R102SpinBath n J) :=
  HilbertBasis.ofRepr (r102CubeBathBlockEquiv (r102OriginalSlabSectorWeyl Ω g site)).symm

theorem r102_original_slab_sector_weyl_force {Ω : J→ℝ} (hΩ : ∀j,0<Ω j)
    (g : J→ℝ) (site : J→Fin n) (x : Cube n) :
    r102OriginalSlabSectorWeyl Ω g site x = fockWeyl (forceDisplacement Ω (r102SiteForce Ω g site x)) := by
  unfold r102OriginalSlabSectorWeyl
  rw [←r102_original_sector_force Ω g site x,physicalSpinDisplacement hΩ]

theorem r102_original_unperturbed_slab_basis_at (Ω g : J→ℝ) (site : J→Fin n)
    (p : R102SpinOccupation n J) :
    r102OriginalUnperturbedSlabBasis Ω g site p =
      r102CubeBathSection p.1 (r102OriginalSlabSectorWeyl Ω g site p.1 (lp.single 2 p.2 1)) := by
  rcases p with ⟨x,m⟩
  let W := r102CubeBathBlockEquiv (r102OriginalSlabSectorWeyl Ω g site)
  let B := r102OriginalUnperturbedSlabBasis Ω g site
  have hw : B.repr.symm = W := LinearIsometryEquiv.symm_symm W
  have h0 : B (x,m) = W (lp.single 2 (x,m) 1) := by
    calc
      _ = B.repr.symm (lp.single 2 (x,m) 1) := (B.repr_symm_single (x,m)).symm
      _ = _ := congrArg (fun V : R102SpinBath n J ≃ₗᵢ[ℝ] R102SpinBath n J =>
        V (lp.single 2 (x,m) 1)) hw
  have hd : r102CubeBathSection x (lp.single 2 m 1) = lp.single 2 (x,m) 1 :=
    r102_cube_bath_section_delta (S:=Cube n) (J:=J) x m
  exact h0.trans ((congrArg W hd.symm).trans
    (r102_cube_bath_block_equiv_section (r102OriginalSlabSectorWeyl Ω g site) x _))

def r102OriginalUnperturbedSlabEnergy (Ω g : J→ℝ) (E : Cube n→ℝ)
    (p : R102SpinOccupation n J) : ℝ :=
  r102WalshBathEnergy Ω (r102OriginalSlabOffset Ω g E) p

theorem r102_original_unperturbed_slab_energy_exact (Ω g : J→ℝ) (E : Cube n→ℝ)
    (site : J→Fin n) (x : Cube n) (m : J→ℕ) :
    r102OriginalUnperturbedSlabEnergy Ω g E (x,m) =
      E x+drivenEigenvalue Ω (r102OriginalSectorCoupling g site x) (false,m) := by
  unfold r102OriginalUnperturbedSlabEnergy r102WalshBathEnergy r102OriginalSlabOffset drivenEigenvalue
  rw [r102_original_sector_elastic]
  ring

theorem r102_original_unperturbed_slab_energy_floor {Ω : J→ℝ} (hΩ : ∀j,0<Ω j)
    (g : J→ℝ) (E : Cube n→ℝ) (p : R102SpinOccupation n J) :
    -r102OriginalSlabBound Ω g E≤r102OriginalUnperturbedSlabEnergy Ω g E p :=
  r102_walsh_bath_energy_floor hΩ (r102_original_slab_offset_floor Ω g E) p

#print axioms r102_original_unperturbed_slab_basis_at
#print axioms r102_original_slab_sector_weyl_force
#print axioms r102_original_unperturbed_slab_energy_exact
#print axioms r102_original_slab_offset_floor
#print axioms r102_original_unperturbed_slab_energy_floor

end SK.PhysicalRenewal.Mehl

end

-- Source part SKR102UnperturbedSpectralDomain

noncomputable section
open Set Filter Micro
open scoped InnerProductSpace ENNReal lp BigOperators Classical
namespace SK.PhysicalRenewal.Mehl

variable {I E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Maximal spectral domain on the full real Hilbert space. Every
occupation contributes to the square summability test. -/
def r102SpectralNumberDomain (b : HilbertBasis I ℝ E) (ell : I→ℝ) : Submodule ℝ E where
  carrier := {u | Memℓp (fun i => ell i*b.repr u i) 2}
  zero_mem' := by
    change Memℓp (fun i => ell i*b.repr 0 i) 2
    have h0 : (fun i=>ell i*b.repr 0 i)=(0 : I→ℝ) := by
      funext i
      simp only [map_zero,lp.coeFn_zero,Pi.zero_apply,mul_zero]
    rw [h0]
    exact zero_memℓp
  add_mem' {u v} hu hv := by
    change Memℓp (fun i=>ell i*b.repr (u+v) i) 2
    have h : Memℓp ((fun i=>ell i*b.repr u i)+(fun i=>ell i*b.repr v i)) 2 := Memℓp.add hu hv
    change Memℓp (fun i=>ell i*b.repr u i+ell i*b.repr v i) 2 at h
    simpa only [map_add,lp.coeFn_add,Pi.add_apply,mul_add] using h
  smul_mem' c u hu := by
    change Memℓp (fun i=>ell i*b.repr (c • u) i) 2
    have h : Memℓp (c • (fun i=>ell i*b.repr u i)) 2 := Memℓp.const_smul hu c
    change Memℓp (fun i=>c*(ell i*b.repr u i)) 2 at h
    simpa only [map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,mul_left_comm] using h

def r102SpectralNumberAction (b : HilbertBasis I ℝ E) (ell : I→ℝ) :
    r102SpectralNumberDomain b ell →ₗ[ℝ] E where
  toFun u := b.repr.symm ⟨fun i=>ell i*b.repr (u:E) i,u.property⟩
  map_add' u v := by
    apply b.repr.injective
    rw [LinearIsometryEquiv.apply_symm_apply,map_add,LinearIsometryEquiv.apply_symm_apply,
      LinearIsometryEquiv.apply_symm_apply]
    apply lp.ext
    funext i
    change ell i*b.repr ((u:E)+(v:E)) i = ell i*b.repr (u:E) i+ell i*b.repr (v:E) i
    rw [map_add,lp.coeFn_add,Pi.add_apply,mul_add]
  map_smul' c u := by
    apply b.repr.injective
    rw [LinearIsometryEquiv.apply_symm_apply,map_smul,LinearIsometryEquiv.apply_symm_apply]
    apply lp.ext
    funext i
    change ell i*b.repr (c • (u:E)) i = c*(ell i*b.repr (u:E) i)
    rw [map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,mul_left_comm]

def r102SpectralNumber (b : HilbertBasis I ℝ E) (ell : I→ℝ) : E →ₗ.[ℝ] E :=
  ⟨r102SpectralNumberDomain b ell,r102SpectralNumberAction b ell⟩

theorem r102_spectral_number_repr (b : HilbertBasis I ℝ E) (ell : I→ℝ)
    (u : (r102SpectralNumber b ell).domain) (i : I) :
    b.repr (r102SpectralNumber b ell u) i=ell i*b.repr (u:E) i := by
  change b.repr (b.repr.symm (⟨fun i=>ell i*b.repr (u:E) i,u.property⟩ : lp _ 2)) i=_
  rw [LinearIsometryEquiv.apply_symm_apply]

theorem r102_spectral_number_mode_mem (b : HilbertBasis I ℝ E) (ell : I→ℝ) (i : I) :
    b i∈(r102SpectralNumber b ell).domain := by
  change Memℓp (fun j=>ell j*b.repr (b i) j) 2
  rw [b.repr_self]
  have h : (fun j=>ell j*(lp.single (E:=fun _ : I=>ℝ) 2 i 1) j) =
      (lp.single 2 i (ell i) : lp (fun _ : I=>ℝ) 2) := by
    funext j
    by_cases hj : j=i
    · subst j
      rw [lp.single_apply_self,lp.single_apply_self,mul_one]
    · rw [lp.single_apply_ne _ _ _ hj,lp.single_apply_ne _ _ _ hj,mul_zero]
  rw [h]
  exact lp.memℓp _

theorem r102_spectral_number_mode (b : HilbertBasis I ℝ E) (ell : I→ℝ) (i : I) :
    r102SpectralNumber b ell ⟨b i,r102_spectral_number_mode_mem b ell i⟩=ell i • b i := by
  apply b.repr.injective
  apply lp.ext
  funext j
  rw [r102_spectral_number_repr,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  change ell j*b.repr (b i) j=ell i*b.repr (b i) j
  rw [b.repr_self]
  by_cases hj : j=i
  · subst j
    rfl
  · rw [lp.single_apply_ne _ _ _ hj,mul_zero,mul_zero]

theorem r102_spectral_number_domain_dense (b : HilbertBasis I ℝ E) (ell : I→ℝ) :
    Dense ((r102SpectralNumber b ell).domain : Set E) := by
  intro u
  refine isClosed_closure.mem_of_tendsto (b.hasSum_repr u) ?_
  exact Eventually.of_forall fun s=>subset_closure (((r102SpectralNumber b ell).domain).sum_mem
    fun i _=>((r102SpectralNumber b ell).domain).smul_mem _ (r102_spectral_number_mode_mem b ell i))

theorem r102_spectral_number_symmetric (b : HilbertBasis I ℝ E) (ell : I→ℝ) :
    (r102SpectralNumber b ell).IsFormalAdjoint (r102SpectralNumber b ell) := by
  intro u v
  rw [←b.repr.inner_map_map,←b.repr.inner_map_map,lp.inner_eq_tsum,lp.inner_eq_tsum]
  apply tsum_congr
  intro i
  rw [r102_spectral_number_repr,r102_spectral_number_repr,Real.inner_apply,Real.inner_apply]
  ring

variable [CompleteSpace E]

/-- The genuine unbounded operator is self-adjoint on the maximal
weighted domain, via one onto real shift, without requiring an
unbounded operator API to construct a new functional calculus. -/
theorem r102_spectral_number_selfAdjoint (b : HilbertBasis I ℝ E) (ell : I→ℝ)
    {C : ℝ} (hfloor : ∀i,-C≤ell i) : IsSelfAdjoint (r102SpectralNumber b ell) := by
  let R := C+1
  have h1 (i : I) : 1≤ell i+R := by
    have := hfloor i
    dsimp only [R]
    linarith
  have hb (i : I) : |(ell i+R)⁻¹|≤1 :=
    (abs_of_nonneg (inv_nonneg.mpr ((zero_le_one : (0:ℝ)≤1).trans (h1 i)))).trans_le
      (inv_le_one_of_one_le₀ (h1 i))
  let M := realDiagonal (fun i=>(ell i+R)⁻¹) 1 zero_le_one hb
  apply SKFock.selfAdjoint_of_surjective_real_shift _ (r102_spectral_number_domain_dense b ell)
    (r102_spectral_number_symmetric b ell) R
  intro u
  let w := b.repr u
  let k := M w
  have hk (i : I) : (ell i+R)*k i=w i := by
    change (ell i+R)*((ell i+R)⁻¹*w i)=w i
    rw [←mul_assoc,mul_inv_cancel₀ (zero_lt_one.trans_le (h1 i)).ne',one_mul]
  let v := b.repr.symm k
  have hv : v∈(r102SpectralNumber b ell).domain := by
    change Memℓp (fun i=>ell i*b.repr (b.repr.symm k) i) 2
    rw [LinearIsometryEquiv.apply_symm_apply]
    have he : (fun i=>ell i*k i)=(w-R • k : lp (fun _ : I=>ℝ) 2) := by
      funext i
      rw [lp.coeFn_sub,Pi.sub_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,←hk]
      ring
    rw [he]
    exact (w-R • k).property
  refine ⟨⟨v,hv⟩,?_⟩
  apply b.repr.injective
  apply lp.ext
  funext i
  rw [map_add,map_smul,lp.coeFn_add,Pi.add_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,
    r102_spectral_number_repr]
  change ell i*b.repr (b.repr.symm k) i + R*b.repr (b.repr.symm k) i=w i
  rw [LinearIsometryEquiv.apply_symm_apply,←add_mul,hk]

variable {n : ℕ} {J : Type*} [Fintype J]

/-- True unperturbed per-slab operator D_s, with the common underlying
Hilbert space even as all bath displacements change with the slab. -/
def r102OriginalUnperturbedSlabD (Ω g : J→ℝ) (site : J→Fin n) (e : Cube n→ℝ) :
    R102SpinBath n J →ₗ.[ℝ] R102SpinBath n J :=
  r102SpectralNumber (r102OriginalUnperturbedSlabBasis Ω g site)
    (r102OriginalUnperturbedSlabEnergy Ω g e)

theorem r102_original_unperturbed_slab_D_selfAdjoint {Ω : J→ℝ} (hΩ : ∀j,0<Ω j)
    (g : J→ℝ) (site : J→Fin n) (e : Cube n→ℝ) :
    IsSelfAdjoint (r102OriginalUnperturbedSlabD Ω g site e) :=
  r102_spectral_number_selfAdjoint _ _ (r102_original_unperturbed_slab_energy_floor hΩ g e)

theorem r102_original_unperturbed_slab_D_eigen (Ω g : J→ℝ) (site : J→Fin n)
    (e : Cube n→ℝ) (i : R102SpinOccupation n J) :
    ∃ u : (r102OriginalUnperturbedSlabD Ω g site e).domain,
      (u:R102SpinBath n J)=r102OriginalUnperturbedSlabBasis Ω g site i ∧
      r102OriginalUnperturbedSlabD Ω g site e u = r102OriginalUnperturbedSlabEnergy Ω g e i •
        r102OriginalUnperturbedSlabBasis Ω g site i :=
  ⟨⟨_,r102_spectral_number_mode_mem _ _ i⟩,rfl,r102_spectral_number_mode _ _ i⟩

#print axioms r102_spectral_number_selfAdjoint
#print axioms r102_original_unperturbed_slab_D_selfAdjoint
#print axioms r102_original_unperturbed_slab_D_eigen

end SK.PhysicalRenewal.Mehl

end

-- Source part SKR102OriginalUnperturbedSlabHeat

noncomputable section
open Set Micro Finset
open scoped InnerProductSpace ENNReal lp BigOperators Classical
namespace SK.PhysicalRenewal.Mehl

variable {n : ℕ} {J : Type*}

private theorem r102_cube_bath_section_norm (s : Cube n) (x : FiniteBathFock J) :
    ‖r102CubeBathSection s x‖=‖x‖ := by
  have h : ‖r102CubeBathSection s x‖^2=‖x‖^2 := by
    rw [r102_cube_bath_norm_sq]
    have hv (r : Cube n) :
        ‖r102CubeBathSlice r (r102CubeBathSection s x)‖^2=if r=s then ‖x‖^2 else 0 := by
      rw [r102_cube_bath_section_slice]
      split <;> simp_all
    simp_rw [hv]
    rw [Finset.sum_ite_eq']
    simp
  exact le_antisymm ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h.le)
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h.ge)

/-- Linear section of an original finite spin label. -/
def r102CubeBathSectionL (s : Cube n) : FiniteBathFock J →L[ℝ] R102SpinBath n J :=
  (show FiniteBathFock J →ₗ[ℝ] R102SpinBath n J from {
    toFun := r102CubeBathSection s
    map_add' := by
      intro u v
      apply r102_cube_bath_ext
      intro r
      simp only [r102_cube_bath_slice_add,r102_cube_bath_section_slice]
      split <;> simp_all
    map_smul' := by
      intro c u
      apply r102_cube_bath_ext
      intro r
      simp only [r102_cube_bath_slice_smul,r102_cube_bath_section_slice,RingHom.id_apply]
      split <;> simp_all }).mkContinuous 1 (fun x=>by
    change ‖r102CubeBathSection s x‖≤1*‖x‖
    rw [r102_cube_bath_section_norm,one_mul])

@[simp] theorem r102_cube_bath_sectionL_apply (s : Cube n) (u : FiniteBathFock J) :
    r102CubeBathSectionL s u=r102CubeBathSection s u := rfl

variable [Fintype J] {Ω : J→ℝ}

/-- Bounded heat of the unperturbed D only, in the exact spectral
basis expected by the two-slab trace theorem. -/
def r102OriginalUnperturbedSlabHeat (hΩ : ∀j,0<Ω j) (g : J→ℝ)
    (site : J→Fin n) (E : Cube n→ℝ) (t : ℝ) :
    R102SpinBath n J →L[ℝ] R102SpinBath n J :=
  r102SpinBathSlabHeat hΩ (r102OriginalUnperturbedSlabBasis Ω g site)
    (r102_original_slab_offset_floor Ω g E) t

private def r102FrozenOscillatorHeatL (hΩ : ∀j,0<Ω j) {t : ℝ} (ht : 0<t)
    (U : FiniteBathFock J ≃ₗᵢ[ℝ] FiniteBathSpatial J) (f : J→ℝ) (e : ℝ) :
    FiniteBathFock J→L[ℝ] FiniteBathFock J :=
  Real.exp (t*(zeroPoint Ω-e)) •
    (U.symm.toLinearIsometry.toContinuousLinearMap.comp
      ((finiteDrivenHeatOp hΩ ht f).comp U.toLinearIsometry.toContinuousLinearMap))

private theorem r102_frozen_oscillator_heatL_apply (hΩ : ∀j,0<Ω j) {t : ℝ} (ht : 0<t)
    (U : FiniteBathFock J ≃ₗᵢ[ℝ] FiniteBathSpatial J) (f : J→ℝ) (e : ℝ)
    (u : FiniteBathFock J) :
    r102FrozenOscillatorHeatL hΩ ht U f e u = r102FrozenOscillatorHeat hΩ ht U f e u := rfl

private theorem r102_original_sector_bath_mode (hΩ : ∀j,0<Ω j) {t : ℝ} (ht : 0<t)
    (U : FiniteBathFock J ≃ₗᵢ[ℝ] FiniteBathSpatial J)
    (hU : ∀ z,U (finiteFockCoherent z)=finiteSpatialLp hΩ z)
    (g : J→ℝ) (site : J→Fin n) (E : Cube n→ℝ) (x : Cube n) (m : J→ℕ) :
    let z := r102OriginalSlabSectorWeyl Ω g site x (lp.single 2 m 1)
    r102FrozenOscillatorHeat hΩ ht U (r102SiteForce Ω g site x) (E x) z =
      Real.exp (-t*r102OriginalUnperturbedSlabEnergy Ω g E (x,m)) • z := by
  intro z
  let g' := r102OriginalSectorCoupling g site x
  have hz : originalSpinPlace false z=originalDrivenBasis Ω g' (false,m) := by
    rw [originalDrivenBasis_at]
    rfl
  have h := r102_original_fixed_spin_diagonal_heat hΩ ht U hU site x g E z
  change Real.exp (-t*E x) • realSpectralHeat (originalDrivenBasis Ω g')
      (drivenEigenvalue Ω g') (drivenEigenvalue_lower hΩ g') ht.le (originalSpinPlace false z) =
    originalSpinPlace false (r102FrozenOscillatorHeat hΩ ht U (r102SiteForce Ω g site x) (E x) z) at h
  rw [hz,realSpectralHeat_mode,←hz,smul_smul,←Real.exp_add] at h
  have he := r102_original_unperturbed_slab_energy_exact Ω g E site x m
  rw [show -t*E x+-t*drivenEigenvalue Ω g' (false,m) =
      -t*r102OriginalUnperturbedSlabEnergy Ω g E (x,m) by dsimp only [g']; rw [he]; ring] at h
  have k := congrArg (originalSpinSlice false) h
  rw [originalSpinSlice_place] at k
  have hm (c : ℝ) :
      originalSpinSlice false (c • originalSpinPlace false z)=c • z := by
    apply lp.ext
    funext q
    rw [originalSpinSlice_at,lp.coeFn_smul,Pi.smul_apply,originalSpinPlace_at,if_pos rfl]
    rfl
  rw [hm] at k
  exact k.symm

/-- Exact actual fixed-spin slab heat on every bath vector, not merely
matrix entries on occupations. This reuses the verified original spatial
oscillator equality, and proves only D_s, never the bounded-perturbed slab. -/
theorem r102_original_unperturbed_slab_heat_at_sector (hΩ : ∀j,0<Ω j) {t : ℝ} (ht : 0<t)
    (U : FiniteBathFock J ≃ₗᵢ[ℝ] FiniteBathSpatial J)
    (hU : ∀ z,U (finiteFockCoherent z)=finiteSpatialLp hΩ z)
    (g : J→ℝ) (site : J→Fin n) (E : Cube n→ℝ) (x : Cube n) (u : FiniteBathFock J) :
    r102OriginalUnperturbedSlabHeat hΩ g site E t (r102CubeBathSection x u) =
      r102CubeBathSection x
        (r102FrozenOscillatorHeat hΩ ht U (r102SiteForce Ω g site x) (E x) u) := by
  let W := r102OriginalSlabSectorWeyl Ω g site x
  let Wl := W.toLinearIsometry.toContinuousLinearMap
  let P := r102CubeBathSectionL (J:=J) x
  let A := r102OriginalUnperturbedSlabHeat hΩ g site E t
  let B := r102FrozenOscillatorHeatL hΩ ht U (r102SiteForce Ω g site x) (E x)
  have he : A.comp (P.comp Wl)=P.comp (B.comp Wl) := by
    apply finiteBath_map_eq_of_single
    intro m
    let z : FiniteBathFock J := W (lp.single 2 m 1)
    have eZ : r102CubeBathSection x z=r102OriginalUnperturbedSlabBasis Ω g site (x,m) :=
      (r102_original_unperturbed_slab_basis_at Ω g site (x,m)).symm
    change A (r102CubeBathSection x z)=P (B z)
    have hB := r102_original_sector_bath_mode hΩ ht U hU g site E x m
    change r102FrozenOscillatorHeat hΩ ht U (r102SiteForce Ω g site x) (E x) z =
      Real.exp (-t*r102OriginalUnperturbedSlabEnergy Ω g E (x,m)) • z at hB
    have hBl : B z=Real.exp (-t*r102OriginalUnperturbedSlabEnergy Ω g E (x,m)) • z :=
      (r102_frozen_oscillator_heatL_apply hΩ ht U (r102SiteForce Ω g site x) (E x) z).trans hB
    rw [hBl,map_smul,show P z=r102CubeBathSection x z from rfl,eZ]
    unfold A r102OriginalUnperturbedSlabHeat r102SpinBathSlabHeat spectralOrbit
    simpa only [max_eq_left ht.le,r102OriginalUnperturbedSlabEnergy] using
      (realSpectralHeat_mode (r102OriginalUnperturbedSlabBasis Ω g site)
        (r102WalshBathEnergy Ω (r102OriginalSlabOffset Ω g E))
        (r102_walsh_bath_energy_floor hΩ (r102_original_slab_offset_floor Ω g E))
        (le_max_right t 0) (x,m))
  have huv := congrArg (fun Q : FiniteBathFock J→L[ℝ] R102SpinBath n J=>Q (W.symm u)) he
  change A (P (W (W.symm u)))=P (B (W (W.symm u))) at huv
  rw [W.apply_symm_apply] at huv
  exact huv

/-- A single actual common spatial realization serves all slabs, all
spin sectors, and all positive clocks at these original frequencies. -/
theorem r102_original_unperturbed_slab_common_spatial {Ω : J→ℝ}
    (hΩ : ∀j,0<Ω j) :
    ∃ U : FiniteBathFock J ≃ₗᵢ[ℝ] FiniteBathSpatial J,
      (∀ z,U (finiteFockCoherent z)=finiteSpatialLp hΩ z) ∧
      ∀ (g : J→ℝ) (site : J→Fin n) (E : Cube n→ℝ) (x : Cube n)
          (u : FiniteBathFock J) (t : ℝ) (ht : 0<t),
        r102OriginalUnperturbedSlabHeat hΩ g site E t (r102CubeBathSection x u) =
          r102CubeBathSection x
            (r102FrozenOscillatorHeat hΩ ht U (r102SiteForce Ω g site x) (E x) u) := by
  obtain ⟨U,hU⟩ := finiteMode_spatial_unitary hΩ
  exact ⟨U,hU,fun g site E x u _ ht=>
    r102_original_unperturbed_slab_heat_at_sector hΩ ht U hU g site E x u⟩

#print axioms r102_original_unperturbed_slab_heat_at_sector
#print axioms r102_original_unperturbed_slab_common_spatial
end SK.PhysicalRenewal.Mehl

end

-- Source part SKR102OriginalUnperturbedSlabInputs

noncomputable section
open Set Micro Finset
open scoped InnerProductSpace ENNReal lp BigOperators Classical
namespace SK.PhysicalRenewal.Mehl
variable {n : ℕ} {J : Type*} [Fintype J] {Ω : J→ℝ}

/-- Common finite envelope for the two actual distinct shifted bases.
No ordering of oscillator drives on the two halves is assumed. -/
theorem r102_original_two_slab_offset_bounds (hΩ : ∀j,0<Ω j)
    (g₀ g₁ : J→ℝ) (E₀ E₁ : Cube n→ℝ) :
    let C := max (r102OriginalSlabBound Ω g₀ E₀) (r102OriginalSlabBound Ω g₁ E₁)
    0≤C ∧ (∀x,-C≤r102OriginalSlabOffset Ω g₀ E₀ x) ∧
      (∀x,-C≤r102OriginalSlabOffset Ω g₁ E₁ x) := by
  intro C
  refine ⟨(r102_original_slab_bound_nonneg hΩ g₀ E₀).trans (le_max_left _ _),?_,?_⟩
  · intro x
    exact (neg_le_neg (le_max_left _ _)).trans (r102_original_slab_offset_floor Ω g₀ E₀ x)
  · intro x
    exact (neg_le_neg (le_max_right _ _)).trans (r102_original_slab_offset_floor Ω g₁ E₁ x)

/-- Exact unperturbed trace-class input, including the common free
bath normalizer; no Gibbs bound for a bounded-perturbed slab is claimed. -/
theorem r102_original_unperturbed_slab_partition (hΩ : ∀j,0<Ω j)
    (g : J→ℝ) (E : Cube n→ℝ) {t : ℝ} (ht : 0<t) :
    let F := fun i : R102SpinOccupation n J=>
      Real.exp (-t*r102OriginalUnperturbedSlabEnergy Ω g E i)
    Summable F ∧ 0<(∑' i,F i) ∧
      (∑' i,F i)=(∑ x,Real.exp (-t*r102OriginalSlabOffset Ω g E x))*r102FreeBathPartition Ω t := by
  intro F
  obtain ⟨hG,hSum⟩ := r102_free_bath_partition_exact hΩ ht
  dsimp only at hG hSum
  let f := fun x : Cube n=>Real.exp (-t*r102OriginalSlabOffset Ω g E x)
  let v := fun m : J→ℕ=>Real.exp (-t*∑ j,Ω j*(m j:ℝ))
  have hF : F=(fun p=>f p.1*v p.2) := by
    funext p
    unfold F f v r102OriginalUnperturbedSlabEnergy r102WalshBathEnergy
    rw [←Real.exp_add]
    congr 1
    ring
  have hS : Summable (fun p : R102SpinOccupation n J=>f p.1*v p.2) :=
    (hasSum_fintype f).summable.mul_of_nonneg hG (fun _=>Real.exp_nonneg _) (fun _=>Real.exp_nonneg _)
  rw [hF]
  refine ⟨hS,?_,?_⟩
  · let p : R102SpinOccupation n J := (fun _=>false,fun _=>0)
    exact (mul_pos (Real.exp_pos _) (Real.exp_pos _)).trans_le
      (hS.le_tsum p (fun _ _=>mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)))
  · rw [hS.tsum_prod]
    simp_rw [tsum_mul_left]
    rw [tsum_mul_right,tsum_fintype]
    exact congrArg (fun q : ℝ => (∑ x,f x)*q) hSum

#print axioms r102_original_two_slab_offset_bounds
#print axioms r102_original_unperturbed_slab_partition
end SK.PhysicalRenewal.Mehl

end

