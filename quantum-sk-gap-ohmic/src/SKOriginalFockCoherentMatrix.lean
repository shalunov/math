module

public import SKOriginalCoherentSections
public import SKFockGraphCoherent
public import SKFockCoercivity

@[expose] public section


noncomputable section
open MeasureTheory Filter Set Finset
open scoped InnerProductSpace ENNReal lp

namespace SK.PhysicalRenewal.Mehl

variable {J : Type*} [Fintype J]

theorem originalCoherent_coeff (s : Bool) (z : J→ℝ) (q : SKFock.Index J) :
    originalCoherentSection s z q = (if q.1=s then 1 else 0)*finiteFockAmplitude z q.2 := by
  unfold originalCoherentSection
  rw [originalSpinPlace_at,finiteFockCoherent_at]
  split <;> simp_all

private theorem free_energy_coh_mem {Ω : J→ℝ} (hΩ : ∀ j,0<Ω j) (z : J→ℝ) :
    Memℓp (fun q => (∑ j,Ω j*(q j : ℝ))*finiteFockAmplitude z q) 2 := by
  let a := weightedFockCoherent (freeGraphWeight Ω) (freeGraph_coherent_mem hΩ) z
  let b := finiteFockCoherent z
  have h (q : J→ℕ) : (a-b) q = (∑ j,Ω j*(q j : ℝ))*finiteFockAmplitude z q := by
    change freeGraphWeight Ω q*finiteFockAmplitude z q-finiteFockAmplitude z q = _
    unfold freeGraphWeight
    ring
  have he : ((a-b : FiniteBathFock J) : (J→ℕ)→ℝ) =
      fun q => (∑ j,Ω j*(q j : ℝ))*finiteFockAmplitude z q := funext h
  rw [←he]
  exact lp.memℓp (a-b)

/-- The actual positive-frequency original coherent spin vectors are in the
literal normal-ordered many-mode oscillator operator domain. -/
def originalCoherentDom {Ω : J→ℝ} (hΩ : ∀j,0<Ω j) (s : Bool) (z : J→ℝ) :
    SKFock.bathDomain Ω :=
  ⟨originalCoherentSection s z, (show Memℓp (fun q => SKFock.energy Ω q*originalCoherentSection s z q) 2 by
    apply (SKFock.square_summable_iff _).mp
    refine (summable_prod_of_nonneg (fun p : SKFock.Index J => sq_nonneg
      (SKFock.energy Ω p*originalCoherentSection s z p))).mpr
      ⟨fun r => ?_, summable_of_hasFiniteSupport (Set.toFinite _)⟩
    by_cases hr : r=s
    · simpa only [originalCoherent_coeff,SKFock.energy,hr,if_true,one_mul] using
        (SKFock.square_summable_iff _).mpr (free_energy_coh_mem hΩ z)
    · simpa only [originalCoherent_coeff,hr,if_false,zero_mul,mul_zero,zero_pow two_ne_zero] using
        (summable_zero : Summable (fun _ : J→ℕ => (0:ℝ))))⟩

private theorem fockAmplitude_lower (z : ℝ) (n : ℕ) :
    Real.sqrt ((n:ℝ)+1)*fockAmplitude z (n+1) = z*fockAmplitude z n := by
  have h₁ : 0<(n:ℝ)+1 := by positivity
  have h₂ : 0<(n.factorial:ℝ) := by positivity
  unfold fockAmplitude
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,Real.sqrt_mul h₁.le,pow_succ]
  field_simp [(Real.sqrt_pos.mpr h₁).ne',(Real.sqrt_pos.mpr h₂).ne']

variable [DecidableEq J]

theorem original_coherent_destroy {Ω : J→ℝ} (hΩ : ∀ j,0<Ω j)
    (j : J) (s : Bool) (z : J→ℝ) :
    SKFock.destroyOn Ω hΩ j (originalCoherentDom hΩ s z) =
      z j • originalCoherentSection s z := by
  apply lp.ext
  funext q
  rw [SKFock.destroyOn_at]
  unfold SKFock.lower
  change Real.sqrt ((q.2 j : ℝ)+1)*originalCoherentSection s z (SKFock.up j q) =
    z j*originalCoherentSection s z q
  rw [originalCoherent_coeff,originalCoherent_coeff]
  change Real.sqrt ((q.2 j : ℝ)+1)*((if q.1=s then 1 else 0)*
    finiteFockAmplitude z (Function.update q.2 j (q.2 j+1))) =
      z j*((if q.1=s then 1 else 0)*finiteFockAmplitude z q.2)
  have hProd : finiteFockAmplitude z (Function.update q.2 j (q.2 j+1)) =
      (∏ i ∈ Finset.univ.erase j, fockAmplitude (z i) (q.2 i))*
        fockAmplitude (z j) (q.2 j+1) := by
    unfold finiteFockAmplitude
    rw [←Finset.prod_erase_mul _ _ (Finset.mem_univ j),Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  rw [hProd,show finiteFockAmplitude z q.2 =
      (∏ i ∈ Finset.univ.erase j, fockAmplitude (z i) (q.2 i))*fockAmplitude (z j) (q.2 j) by
    unfold finiteFockAmplitude
    rw [Finset.prod_erase_mul _ _ (Finset.mem_univ j)]]
  rw [show Real.sqrt ((q.2 j : ℝ)+1)*((if q.1=s then 1 else 0)*
      ((∏ i ∈ Finset.univ.erase j, fockAmplitude (z i) (q.2 i))*fockAmplitude (z j) (q.2 j+1))) =
      ((if q.1=s then 1 else 0)*(∏ i ∈ Finset.univ.erase j, fockAmplitude (z i) (q.2 i)))*
        (Real.sqrt ((q.2 j : ℝ)+1)*fockAmplitude (z j) (q.2 j+1)) by ring,
    fockAmplitude_lower]
  ring

theorem original_coherent_create_inner {Ω : J→ℝ} (hΩ : ∀ j,0<Ω j)
    (j : J) (s r : Bool) (z w : J→ℝ) :
    ⟪originalCoherentSection s z, SKFock.createOn Ω hΩ j (originalCoherentDom hΩ r w)⟫_ℝ =
      z j * ((if s=r then 1 else 0)*Real.exp (∑ i,z i*w i)) := by
  let u := originalCoherentDom hΩ r w
  let v := originalCoherentDom hΩ s z
  have hi := SKFock.creator_annihilator_adjoint_identity j u.1 v.1
    (SKFock.bathDomain_to_modeDomain Ω hΩ j u) (SKFock.bathDomain_to_modeDomain Ω hΩ j v)
  change ⟪SKFock.createOn Ω hΩ j u,originalCoherentSection s z⟫_ℝ =
    ⟪originalCoherentSection r w,SKFock.destroyOn Ω hΩ j v⟫_ℝ at hi
  calc
    _ = ⟪SKFock.createOn Ω hΩ j u,originalCoherentSection s z⟫_ℝ := real_inner_comm _ _
    _ = ⟪originalCoherentSection r w,SKFock.destroyOn Ω hΩ j v⟫_ℝ := hi
    _ = _ := by
      rw [show v=originalCoherentDom hΩ s z by rfl,original_coherent_destroy,real_inner_smul_right]
      rw [show ⟪originalCoherentSection r w,originalCoherentSection s z⟫_ℝ =
        ⟪originalCoherentSection s z,originalCoherentSection r w⟫_ℝ from real_inner_comm _ _,
        originalCoherentSection_gram]

/-- Exact normal-ordered original Hamiltonian coefficients on the physical
coherent core, with the genuine annihilator relation verified pointwise.
This identifies the spectral matrix coefficients, not just a continuum
trial kernel with the same static partition. -/
theorem original_coherent_create_destroy_inner {Ω : J→ℝ} (hΩ : ∀j,0<Ω j)
    (j : J) (s r : Bool) (z w : J→ℝ) :
    ⟪originalCoherentSection s z,
      SKFock.createOn Ω hΩ j (originalCoherentDom hΩ r w) +
      SKFock.destroyOn Ω hΩ j (originalCoherentDom hΩ r w)⟫_ℝ =
      (z j+w j)*((if s=r then 1 else 0)*Real.exp (∑ i,z i*w i)) := by
  rw [inner_add_right,original_coherent_create_inner,original_coherent_destroy,
    real_inner_smul_right,originalCoherentSection_gram]
  ring

theorem original_coherent_number_mode {Ω : J→ℝ} (hΩ : ∀j,0<Ω j)
    (j : J) (s : Bool) (z : J→ℝ) (q : SKFock.Index J) :
    z j * SKFock.createOn Ω hΩ j (originalCoherentDom hΩ s z) q =
      (q.2 j : ℝ)*originalCoherentSection s z q := by
  rw [SKFock.createOn_at]
  change z j * SKFock.raise j (originalCoherentSection s z) q = _
  have hd : SKFock.lower j (originalCoherentSection s z) =
      fun q' => z j*originalCoherentSection s z q' := by
    funext q'
    have h := congrFun (congrArg (fun u : SKFock.Fock J => (u : SKFock.Index J → ℝ))
      (original_coherent_destroy hΩ j s z)) q'
    exact h
  rw [← SKFock.raise_lower_exact j (originalCoherentSection s z) q, hd]
  unfold SKFock.raise
  split <;> ring

theorem original_coherent_bath_inner {Ω : J→ℝ} (hΩ : ∀j,0<Ω j)
    (s r : Bool) (z w : J→ℝ) :
    ⟪originalCoherentSection s z, SKFock.bathAction Ω (originalCoherentDom hΩ r w)⟫_ℝ =
      (∑ j,Ω j*z j*w j)*((if s=r then 1 else 0)*Real.exp (∑ i,z i*w i)) := by
  have hb : SKFock.bathAction Ω (originalCoherentDom hΩ r w) =
      ∑ j, (Ω j*w j) • SKFock.createOn Ω hΩ j (originalCoherentDom hΩ r w) := by
    apply lp.ext
    funext q
    change SKFock.energy Ω q * originalCoherentSection r w q = _
    rw [lp.coeFn_sum, Finset.sum_apply]
    unfold SKFock.energy
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    change Ω j*(q.2 j : ℝ)*originalCoherentSection r w q =
      Ω j*w j*SKFock.createOn Ω hΩ j (originalCoherentDom hΩ r w) q
    rw [mul_assoc,mul_assoc,original_coherent_number_mode]
  rw [hb,inner_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [real_inner_smul_right,original_coherent_create_inner]
  ring

omit [DecidableEq J] in
theorem original_coherent_spinZ (s : Bool) (z : J→ℝ) :
    SKFock.spinZ (originalCoherentSection s z) = (if s then (-1:ℝ) else 1) • originalCoherentSection s z := by
  apply lp.ext
  funext q
  rw [SKFock.spinZ_at]
  change SKFock.spinSign q*originalCoherentSection s z q =
    (if s then (-1:ℝ) else 1)*originalCoherentSection s z q
  rw [originalCoherent_coeff]
  by_cases h : q.1=s
  · simp [SKFock.spinSign,h]
  · simp [h]

/-- Exact matrix of the original spin-diagonal unbounded bath Hamiltonian
on the actual coherent graph tests, with the normal-ordered energy
convention used by SKFock. -/
theorem original_diagonal_coherent_matrix {Ω : J→ℝ} (hΩ : ∀j,0<Ω j) (g : J→ℝ)
    (s r : Bool) (z w : J→ℝ) :
    ⟪originalCoherentSection s z, SKFock.coupled Ω hΩ 0 g (originalCoherentDom hΩ r w)⟫_ℝ =
      ((∑ j,Ω j*z j*w j) + (if s then (-1:ℝ) else 1)*(∑ j,g j*(z j+w j))) *
        ((if s=r then 1 else 0)*Real.exp (∑ i,z i*w i)) := by
  change ⟪originalCoherentSection s z,
      SKFock.bathAction Ω (originalCoherentDom hΩ r w) +
      SKFock.perturbation Ω hΩ 0 g (originalCoherentDom hΩ r w)⟫_ℝ = _
  rw [inner_add_right,original_coherent_bath_inner]
  simp only [SKFock.perturbation,neg_zero,zero_smul,zero_add,LinearMap.add_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
  simp only [inner_sum,real_inner_smul_right,←SKFock.spinZ_symmetric,original_coherent_spinZ,
    real_inner_smul_left,original_coherent_create_destroy_inner]
  rw [add_mul]
  congr 1
  rw [Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl (fun j _ => by ring)

#print axioms original_coherent_destroy
#print axioms original_coherent_create_destroy_inner
#print axioms original_diagonal_coherent_matrix

end SK.PhysicalRenewal.Mehl
