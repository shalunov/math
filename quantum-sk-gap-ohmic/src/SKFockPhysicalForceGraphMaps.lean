module

public import SKFockMultiplierGraphCore
public import SKOriginalFockCoherentMatrix
public import SKFockWardFieldQuadratic

@[expose] public section


noncomputable section

namespace SK.PhysicalRenewal.Mehl

open Set Filter MeasureTheory Finset SKFock
open scoped ENNReal InnerProductSpace lp

variable {J : Type*} [Fintype J] [DecidableEq J]

def wardGraphModeBound (Ω : J→ℝ) (j : J) : ℝ :=
  Real.sqrt (1/(4*Ω j*1)+1/1^2)

omit [Fintype J] [DecidableEq J] in
private theorem wardGraphModeBound_nonneg (Ω : J→ℝ) (j : J) :
    0≤wardGraphModeBound Ω j := Real.sqrt_nonneg _

omit [Fintype J] [DecidableEq J] in
private theorem wardGraphModeBound_sq (Ω : J→ℝ) (hΩ : ∀ j,0<Ω j) (j : J) :
    wardGraphModeBound Ω j ^2 = 1/(4*Ω j*1)+1/1^2 :=
  Real.sq_sqrt (by have := hΩ j; positivity)

def wardCreatorGraphCLM (Ω : J→ℝ) (hΩ : ∀ j,0<Ω j) (j : J) : Fock J→L[ℝ] Fock J :=
  ((createOn Ω hΩ j).comp (freeIntoDomain Ω hΩ 1 zero_lt_one)).mkContinuous (wardGraphModeBound Ω j)
    (fun u=>by
      have H := creator_free_resolvent_norm_sq Ω hΩ 1 zero_lt_one j u
      apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (wardGraphModeBound_nonneg Ω j) (norm_nonneg _))).mp
      rw [mul_pow,wardGraphModeBound_sq Ω hΩ j]
      have hEq : (createOn Ω hΩ j).comp (freeIntoDomain Ω hΩ 1 zero_lt_one) u =
          creator j (freeMultiply Ω 1 u) (free_resolvent_mode_domain Ω hΩ 1 zero_lt_one j u) := by
        apply lp.ext
        funext q
        change raise j ((freeIntoDomain Ω hΩ 1 zero_lt_one u).1 : Raw J) q=
          raise j (freeMultiply Ω 1 u) q
        have hu : ((freeIntoDomain Ω hΩ 1 zero_lt_one u).1 : Raw J)=freeMultiply Ω 1 u :=
          funext (freeResolvent_at Ω hΩ 1 zero_lt_one u)
        rw [hu]
      rw [hEq]
      exact H)

def wardDestroyGraphCLM (Ω : J→ℝ) (hΩ : ∀ j,0<Ω j) (j : J) : Fock J→L[ℝ] Fock J :=
  ((destroyOn Ω hΩ j).comp (freeIntoDomain Ω hΩ 1 zero_lt_one)).mkContinuous (wardGraphModeBound Ω j)
    (fun u=>by
      have H := annihilator_free_resolvent_norm_sq Ω hΩ 1 zero_lt_one j u
      apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (wardGraphModeBound_nonneg Ω j) (norm_nonneg _))).mp
      rw [mul_pow,wardGraphModeBound_sq Ω hΩ j]
      have hEq : (destroyOn Ω hΩ j).comp (freeIntoDomain Ω hΩ 1 zero_lt_one) u =
          annihilator j (freeMultiply Ω 1 u) (free_resolvent_mode_domain Ω hΩ 1 zero_lt_one j u) := by
        apply lp.ext
        funext q
        change lower j ((freeIntoDomain Ω hΩ 1 zero_lt_one u).1 : Raw J) q=
          lower j (freeMultiply Ω 1 u) q
        have hu : ((freeIntoDomain Ω hΩ 1 zero_lt_one u).1 : Raw J)=freeMultiply Ω 1 u :=
          funext (freeResolvent_at Ω hΩ 1 zero_lt_one u)
        rw [hu]
      rw [hEq]
      exact H)

def wardBathGraphCLM (Ω : J→ℝ) (hΩ : ∀ j,0<Ω j) (g : J→ℝ) : Fock J→L[ℝ] Fock J :=
  ∑ j,g j • (wardCreatorGraphCLM Ω hΩ j+wardDestroyGraphCLM Ω hΩ j)

theorem wardBathGraphCLM_exact (Ω : J→ℝ) (hΩ : ∀ j,0<Ω j) (g : J→ℝ) (u : Fock J) :
    wardBathGraphCLM Ω hΩ g u = wardBathField Ω hΩ g (freeIntoDomain Ω hΩ 1 zero_lt_one u) := by
  unfold wardBathGraphCLM wardBathField
  rw [_root_.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rfl

def wardWeightedSpinCoherent {Ω : J→ℝ} (hΩ : ∀ j,0<Ω j) (s : Bool) (z : J→ℝ) :
    Fock J := bathPlus Ω 1 (originalCoherentDom hΩ s z)

omit [DecidableEq J] in
theorem wardWeightedSpinCoherent_slice {Ω : J→ℝ} (hΩ : ∀ j,0<Ω j) (s : Bool) (z : J→ℝ) :
    wardWeightedSpinCoherent hΩ s z =
      originalSpinPlace s (weightedFockCoherent (freeGraphWeight Ω) (freeGraph_coherent_mem hΩ) z) := by
  apply lp.ext
  funext p
  unfold wardWeightedSpinCoherent
  rw [bathPlus_at,originalSpinPlace_at]
  change (energy Ω p+1)*originalCoherentSection s z p =
    if p.1=s then freeGraphWeight Ω p.2*finiteFockAmplitude z p.2 else 0
  rw [originalCoherent_coeff]
  by_cases h : p.1=s <;> simp only [h,if_true,if_false,one_mul,zero_mul,mul_zero,freeGraphWeight,
    energy,add_comm]

omit [DecidableEq J] in
/-- The spin-doubled exact number graph coordinate has the true coherent
form core, without assuming any position-domain density after conjugation. -/
theorem ward_weighted_spin_coherent_dense {Ω : J→ℝ} (hΩ : ∀ j,0<Ω j) :
    Dense ((Submodule.span ℝ (range (fun a : Bool×(J→ℝ)=>wardWeightedSpinCoherent hΩ a.1 a.2))) :
      Set (Fock J)) := by
  let K : Submodule ℝ (Fock J) := Submodule.span ℝ (range
    (fun a : Bool×(J→ℝ)=>wardWeightedSpinCoherent hΩ a.1 a.2))
  have hK : Kᗮ=⊥ := by
    apply le_antisymm _ bot_le
    intro u hu
    have ho (s : Bool) (z : J→ℝ) : ⟪u,wardWeightedSpinCoherent hΩ s z⟫_ℝ=0 :=
      (K.mem_orthogonal' u).mp hu _ (Submodule.subset_span ⟨(s,z),rfl⟩)
    have hSlice (s : Bool) : originalSpinSlice s u=0 := by
      have hp (q : J→ℕ) : 0<freeGraphWeight Ω q := by
        unfold freeGraphWeight
        have h : 0≤∑ j,Ω j*(q j : ℝ) :=
          Finset.sum_nonneg (fun j _=>mul_nonneg (hΩ j).le (Nat.cast_nonneg (q j)))
        linarith
      apply weightedFock_total _ hp (freeGraph_coherent_mem hΩ)
      intro z
      have h := ho s z
      rw [wardWeightedSpinCoherent_slice hΩ,←originalSpinPlace_decomposition u,inner_add_left,
        originalSpinPlace_inner,originalSpinPlace_inner] at h
      cases s <;> simpa using h
    rw [Submodule.mem_bot,←originalSpinPlace_decomposition u,hSlice false,hSlice true]
    apply lp.ext
    funext p
    rw [lp.coeFn_add]
    simp [originalSpinPlace_at]
  rw [dense_iff_closure_eq]
  change (K.topologicalClosure : Set (Fock J))=Set.univ
  rw [←K.orthogonal_orthogonal_eq_closure,hK,Submodule.bot_orthogonal_eq_top,Submodule.top_coe]

/-- The actual original bath coordinate multiplication extends from its
literal coherent matrix equality to all vectors in the true number
operator domain. This theorem does not assume bounded multiplication in
the spatial Hilbert norm. -/
theorem original_force_multiplier_of_coherent_core {Ω : J→ℝ}
    (hΩ : ∀ j,0<Ω j) (g : J→ℝ)
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (W : Fock J→L[ℝ] Lp ℝ 2 μ) (Q : X→ℝ)
    (hcore : ∀ s z, W (wardBathField Ω hΩ g (originalCoherentDom hΩ s z)) =ᵐ[μ]
      (fun x=>Q x*W (originalCoherentSection s z) x))
    (u : bathDomain Ω) :
    W (wardBathField Ω hΩ g u) =ᵐ[μ] (fun x=>Q x*W u.1 x) := by
  let A := W.comp (freeResolvent Ω hΩ 1 zero_lt_one)
  let C := W.comp (wardBathGraphCLM Ω hΩ g)
  let S := range (fun a : Bool×(J→ℝ)=>wardWeightedSpinCoherent hΩ a.1 a.2)
  let z := bathPlus Ω 1 u
  have hA (u' : bathDomain Ω) :
      A (bathPlus Ω 1 u')=W u'.1 := by
    change W (freeResolvent Ω hΩ 1 zero_lt_one (bathPlus Ω 1 u'))=_
    rw [←freeIntoDomain_coe,free_bathPlus]
  have hC (u' : bathDomain Ω) :
      C (bathPlus Ω 1 u')=W (wardBathField Ω hΩ g u') := by
    change W (wardBathGraphCLM Ω hΩ g (bathPlus Ω 1 u'))=_
    rw [wardBathGraphCLM_exact,free_bathPlus]
  have hGen (v : Fock J) (hv : v∈S) :
      ∀ᵐ x ∂μ,C v x=Q x*A v x := by
    obtain ⟨⟨s,w⟩,hw⟩ := hv
    rw [←hw]
    change ∀ᵐ x ∂μ,
      C (bathPlus Ω 1 (originalCoherentDom hΩ s w)) x=
        Q x*A (bathPlus Ω 1 (originalCoherentDom hΩ s w)) x
    rw [hA,hC]
    exact hcore s w
  have hSpan (v : Fock J) (hv : v∈Submodule.span ℝ S) :
      ∀ᵐ x ∂μ,C v x=Q x*A v x := by
    induction hv using Submodule.span_induction with
    | mem v hv => exact hGen v hv
    | zero =>
      rw [map_zero,map_zero]
      filter_upwards [Lp.coeFn_zero ℝ 2 (μ)] with x hx
      change (0 : Lp ℝ 2 μ) x = 0 at hx
      rw [hx,mul_zero]
    | add v w _ _ hV hW =>
      rw [map_add,map_add]
      filter_upwards [hV,hW,Lp.coeFn_add (C v) (C w),Lp.coeFn_add (A v) (A w)]
        with x hv hw hc ha
      change (C v+C w) x=C v x+C w x at hc
      change (A v+A w) x=A v x+A w x at ha
      rw [hc,ha,hv,hw,mul_add]
    | smul a v _ hV =>
      rw [map_smul,map_smul]
      filter_upwards [hV,Lp.coeFn_smul a (C v),Lp.coeFn_smul a (A v)]
        with x hv hc ha
      change (a • C v) x=a*C v x at hc
      change (a • A v) x=a*A v x at ha
      rw [hc,ha,hv]
      ring
  have hExact := SKFock.lp_multiplier_of_dense_graph_coordinate Q A C
    (ward_weighted_spin_coherent_dense hΩ) hSpan z
  change ∀ᵐ x ∂μ,C (bathPlus Ω 1 u) x=Q x*A (bathPlus Ω 1 u) x at hExact
  rwa [hA,hC] at hExact

end SK.PhysicalRenewal.Mehl

#print axioms SK.PhysicalRenewal.Mehl.ward_weighted_spin_coherent_dense
#print axioms SK.PhysicalRenewal.Mehl.original_force_multiplier_of_coherent_core
