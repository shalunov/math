module

public import SKR102SlabDrivenClosedKernel
public import SKOriginalDiagonalHeatMatch
public import SKR102OriginalModulatedOscillator

@[expose] public section


noncomputable section
open Set Filter Finset MeasureTheory Micro Finset
open scoped ENNReal InnerProductSpace lp
namespace SK.PhysicalRenewal.Mehl
variable {J : Type*} [Fintype J] {Ω : J→ℝ}

/-- The genuine normal-ordered embedding of one frozen spin diagonal.
The diagonal energy E is a fixed scalar potential for that spin. -/
def r102FrozenOscillatorHeat (hΩ : ∀j,0<Ω j) {t : ℝ} (ht : 0<t)
    (U : FiniteBathFock J ≃ₗᵢ[ℝ] FiniteBathSpatial J) (f : J→ℝ) (E : ℝ)
    (x : FiniteBathFock J) : FiniteBathFock J :=
  Real.exp (t*(zeroPoint Ω-E)) • U.symm (finiteDrivenHeatOp hΩ ht f (U x))

/-- Exact one-sector spectral heat identification, in the true Fock
eigenbasis and with the original zero-point shift, for any vector of
literal signed oscillator couplings and any instantaneous diagonal energy. -/
theorem r102_frozen_oscillator_heat_exact (hΩ : ∀j,0<Ω j) {t : ℝ} (ht : 0<t)
    (U : FiniteBathFock J ≃ₗᵢ[ℝ] FiniteBathSpatial J)
    (hU : ∀ z,U (finiteFockCoherent z)=finiteSpatialLp hΩ z)
    (g : J→ℝ) (E : ℝ) (x : FiniteBathFock J) :
    Real.exp (-t*E) • realSpectralHeat (originalDrivenBasis Ω g) (drivenEigenvalue Ω g)
      (drivenEigenvalue_lower hΩ g) ht.le (originalSpinPlace false x) =
    originalSpinPlace false (r102FrozenOscillatorHeat hΩ ht U (physicalSpinForce Ω g false) E x) := by
  rw [original_diagonal_heat_at_spin hΩ ht g false U hU,smul_smul,←Real.exp_add]
  unfold r102FrozenOscillatorHeat
  change _ = (originalSpinPlaceL false) (Real.exp (t*(zeroPoint Ω-E)) •
    U.symm (finiteDrivenHeatOp hΩ ht (physicalSpinForce Ω g false) (U x)))
  rw [map_smul,show -t*E+t*zeroPoint Ω=t*(zeroPoint Ω-E) by ring]
  rfl

def r102FrozenOscillatorWord (hΩ : ∀j,0<Ω j)
    (U : FiniteBathFock J ≃ₗᵢ[ℝ] FiniteBathSpatial J)
    (f : ℕ→J→ℝ) (E : ℕ→ℝ) (d : ℕ→{t : ℝ // 0<t})
    (x : FiniteBathFock J) : ℕ→FiniteBathFock J
  | 0=>r102FrozenOscillatorHeat hΩ (d 0).property U (f 0) (E 0) x
  | n+1=>r102FrozenOscillatorHeat hΩ (d (n+1)).property U (f (n+1)) (E (n+1))
    (r102FrozenOscillatorWord hΩ U f E d x n)

def r102NormalOrderDiagonalAction (Ω : J→ℝ) (E : ℕ→ℝ)
    (d : ℕ→{t : ℝ // 0<t}) (n : ℕ) : ℝ :=
  ∑ k∈range (n+1),(d k:ℝ)*(zeroPoint Ω-E k)

theorem r102_frozen_oscillator_word_spatial (hΩ : ∀j,0<Ω j)
    (U : FiniteBathFock J ≃ₗᵢ[ℝ] FiniteBathSpatial J)
    (f : ℕ→J→ℝ) (E : ℕ→ℝ) (d : ℕ→{t : ℝ // 0<t}) (x : FiniteBathFock J) (n : ℕ) :
    U (r102FrozenOscillatorWord hΩ U f E d x n)=
      Real.exp (r102NormalOrderDiagonalAction Ω E d n) •
        r102VariableSpatialWord hΩ f d (U x) n := by
  induction n with
  | zero =>
    simp [r102FrozenOscillatorWord,r102FrozenOscillatorHeat,r102VariableSpatialWord,
      r102NormalOrderDiagonalAction]
  | succ n hn =>
    rw [r102FrozenOscillatorWord,r102FrozenOscillatorHeat,map_smul,U.apply_symm_apply,hn,map_smul,
      smul_smul,←Real.exp_add,r102VariableSpatialWord]
    have he : r102NormalOrderDiagonalAction Ω E d (n+1) =
       r102NormalOrderDiagonalAction Ω E d n+(d (n+1):ℝ)*(zeroPoint Ω-E (n+1)) := by
      unfold r102NormalOrderDiagonalAction
      rw [Finset.sum_range_succ]
    rw [he,add_comm (r102NormalOrderDiagonalAction Ω E d n)]

theorem r102_variable_spatial_word_smul (hΩ : ∀j,0<Ω j)
    (f : ℕ→J→ℝ) (d : ℕ→{t : ℝ // 0<t}) (x : FiniteBathSpatial J)
    (n : ℕ) (c : ℝ) :
    r102VariableSpatialWord hΩ f d (c • x) n =
      c • r102VariableSpatialWord hΩ f d x n := by
  induction n with
  | zero => simp [r102VariableSpatialWord]
  | succ n hn => simp only [r102VariableSpatialWord,hn,map_smul]

theorem r102_two_slab_fixed_occupation_trace (hΩ : ∀j,0<Ω j)
    (U : FiniteBathFock J ≃ₗᵢ[ℝ] FiniteBathSpatial J)
    (f g : ℕ→J→ℝ) (E V : ℕ→ℝ) (d e : ℕ→{t : ℝ // 0<t}) (n m : ℕ) :
    let D := fun i : Fin (n+1+m+1)=>twoSlabLengths (fun k=>(d k:ℝ)) (fun k=>(e k:ℝ)) n i
    let F := fun i : Fin (n+1+m+1)=>twoSlabLengths f g n i
    (∑' q : J→ℕ, ⟪lp.single 2 q (1:ℝ),
      r102FrozenOscillatorWord hΩ U g V e
        (r102FrozenOscillatorWord hΩ U f E d (lp.single 2 q (1:ℝ)) n) m⟫_ℝ) =
      Real.exp (r102NormalOrderDiagonalAction Ω E d n+
        r102NormalOrderDiagonalAction Ω V e m+r102VariableModeAction Ω D F) *
      freeSpatialOscillatorFactor Ω (orderedClockSum (fun k=>d k) n+orderedClockSum (fun k=>e k) m) := by
  intro D F
  let b : HilbertBasis (J→ℕ) ℝ (FiniteBathSpatial J) := HilbertBasis.ofRepr U.symm
  have hb (q : J→ℕ) : b q=U (lp.single 2 q 1) := by
    refine (b.repr_symm_single q).symm.trans ?_
    change U.symm.symm (lp.single 2 q 1)=_
    rw [LinearIsometryEquiv.symm_symm]
  have h (q : J→ℕ) :
    ⟪lp.single 2 q (1:ℝ),
      r102FrozenOscillatorWord hΩ U g V e
        (r102FrozenOscillatorWord hΩ U f E d (lp.single 2 q (1:ℝ)) n) m⟫_ℝ =
      Real.exp (r102NormalOrderDiagonalAction Ω E d n+r102NormalOrderDiagonalAction Ω V e m) *
        ⟪b q,r102VariableSpatialWord hΩ g e (r102VariableSpatialWord hΩ f d (b q) n) m⟫_ℝ := by
    rw [←U.inner_map_map, r102_frozen_oscillator_word_spatial,
      r102_frozen_oscillator_word_spatial,←hb,r102_variable_spatial_word_smul,smul_smul,
      real_inner_smul_right,Real.exp_add,mul_comm (Real.exp (r102NormalOrderDiagonalAction Ω V e m))]
  simp_rw [h]
  rw [tsum_mul_left,r102_variable_two_slab_spatial_trace hΩ f g d e n m b]
  rw [←mul_assoc,←Real.exp_add]

/-- Fixed *labeled* spin word: every flip is the actual coordinate
flip, not a one-spin Pauli substitution. -/
def r102FollowLabeledFlips {N : ℕ} (x : Cube N) (label : ℕ→Fin N) : ℕ→Cube N
  | 0=>x
  | k+1=>Micro.flip (label k) (r102FollowLabeledFlips x label k)

def r102SiteForce {N : ℕ} (Ω g : J→ℝ) (site : J→Fin N) (x : Cube N) : J→ℝ :=
  fun j=>physicalSpinForce Ω g (x (site j)) j

/-- The signed couplings in the independent oscillator coordinates are
the literal ones in the original Hamiltonian. This records the exact
operator identification of each gap before summing any spin words. -/
theorem r102_original_fixed_spin_diagonal_heat {N : ℕ} (hΩ : ∀j,0<Ω j) {t : ℝ}
    (ht : 0<t) (U : FiniteBathFock J ≃ₗᵢ[ℝ] FiniteBathSpatial J)
    (hU : ∀ z,U (finiteFockCoherent z)=finiteSpatialLp hΩ z) (site : J→Fin N)
    (spin : Cube N) (g : J→ℝ) (E : Cube N→ℝ) (x : FiniteBathFock J) :
    let g' := fun j=>physicalSpinSign (spin (site j))*g j
    Real.exp (-t*E spin) • realSpectralHeat (originalDrivenBasis Ω g') (drivenEigenvalue Ω g')
      (drivenEigenvalue_lower hΩ g') ht.le (originalSpinPlace false x) =
    originalSpinPlace false (r102FrozenOscillatorHeat hΩ ht U (r102SiteForce Ω g site spin) (E spin) x) := by
  intro g'
  rw [r102_frozen_oscillator_heat_exact hΩ ht U hU]
  have L : physicalSpinForce Ω g' false=r102SiteForce Ω g site spin := by
    funext j
    unfold g' r102SiteForce physicalSpinForce
    change -physicalSpinSign false*(physicalSpinSign (spin (site j))*g j)*Real.sqrt (2*Ω j)=
      -physicalSpinSign (spin (site j))*g j*Real.sqrt (2*Ω j)
    rw [show physicalSpinSign false=1 from rfl]
    ring
  rw [L]

#print axioms r102_frozen_oscillator_heat_exact
#print axioms r102_two_slab_fixed_occupation_trace
#print axioms r102_original_fixed_spin_diagonal_heat
end SK.PhysicalRenewal.Mehl
