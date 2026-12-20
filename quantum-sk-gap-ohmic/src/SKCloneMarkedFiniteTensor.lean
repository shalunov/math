module
public import SKCloneMarkedWindowLower
public import Mathlib.Analysis.Matrix.Order

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Matrix Finset Micro WardSpectral
open scoped ENNReal Classical BigOperators MatrixOrder
namespace SK

set_option maxHeartbeats 800000
variable {n : ℕ} {R : Type} [Fintype R]

def r102ReflectionAtom (S : Finset ℝ) (β : ℝ) (g h : HalfPins S n) (p : History n) : ℝ :=
  if forwardRead S p=g ∧ reflectRead S β p=h then 1 else 0

theorem r102_reflection_atom_eq (S : Finset ℝ) (β : ℝ) (g h : HalfPins S n) (p : History n) :
    (r102ReflectionAtom S β g h p : ℂ) =
      observe (spinPath p) (replicaReflectedPlan S β g h) := by
  unfold r102ReflectionAtom replicaReflectedPlan
  rw [observe_append,observe_mirror]
  simp only [exact_reflectPin_read]
  change Complex.ofReal (if forwardRead S p=g ∧ reflectRead S β p=h then (1:ℝ) else 0)=
    (if forwardRead S p=g then (1:ℂ) else 0) * star (if reflectRead S β p=h then (1:ℂ) else 0)
  by_cases h₁ : forwardRead S p=g <;> by_cases h₂ : reflectRead S β p=h <;> simp [h₁,h₂]

def r102ReflectionMatrix (S : Finset ℝ) (β : ℝ) (μ : Measure (History n)) :
    Matrix (HalfPins S n) (HalfPins S n) ℝ := fun g h=>∫ p,r102ReflectionAtom S β g h p ∂μ

theorem r102_reflection_atom_int (μ : Measure (History n)) [IsFiniteMeasure μ]
    (S : Finset ℝ) (β : ℝ) (g h : HalfPins S n) :
    Integrable (r102ReflectionAtom S β g h) μ := by
  have ho : Integrable (fun p : History n=>observe (spinPath p) (replicaReflectedPlan S β g h)) μ :=
    obs_int _ _
  have hI := ho.re
  refine hI.congr (ae_of_all _ fun p=>?_)
  change (observe (spinPath p) (replicaReflectedPlan S β g h)).re=r102ReflectionAtom S β g h p
  rw [← r102_reflection_atom_eq,Complex.ofReal_re]

theorem r102_reflection_matrix_posSemidef (μ : Measure (History n)) [IsFiniteMeasure μ]
    (S : Finset ℝ) (β : ℝ)
    (hSym : ∀ g h,r102ReflectionMatrix S β μ g h=r102ReflectionMatrix S β μ h g)
    (hSquare : ∀ F : HalfPins S n→ℝ,0≤∫ p,F (forwardRead S p)*F (reflectRead S β p) ∂μ) :
    (r102ReflectionMatrix S β μ).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · apply Matrix.ext
    intro g h
    simpa only [Matrix.conjTranspose_apply,star_trivial] using hSym h g
  · intro F
    have e (p : History n) : F (forwardRead S p)*F (reflectRead S β p) =
        ∑ g : HalfPins S n,∑ h : HalfPins S n,F g*F h*r102ReflectionAtom S β g h p := by
      unfold r102ReflectionAtom
      simp only [mul_ite,mul_one,mul_zero]
      have cond (g : HalfPins S n) :
          (∑ h : HalfPins S n,if forwardRead S p=g ∧ reflectRead S β p=h then F g*F h else 0)=
            if forwardRead S p=g then F g*F (reflectRead S β p) else 0 := by
        by_cases h : forwardRead S p=g <;> simp [h,eq_comm]
      simp_rw [cond]
      simp [eq_comm]
    have hI := hSquare F
    simp_rw [e] at hI
    rw [integral_finsetSum _ (fun g _=>integrable_finsetSum _ (fun h _=>
        (r102_reflection_atom_int μ S β g h).const_mul _))] at hI
    simp_rw [integral_finsetSum _ (fun h _=>(r102_reflection_atom_int μ S β _ h).const_mul _),
      integral_const_mul] at hI
    change 0≤∑ g : HalfPins S n,∑ h : HalfPins S n,
       F g*F h*r102ReflectionMatrix S β μ g h at hI
    simp only [dotProduct,mulVec,Pi.star_apply,star_trivial,mul_sum]
    refine hI.trans_eq (Finset.sum_congr rfl (fun g _=>Finset.sum_congr rfl (fun h _=>?_)))
    ring

/-- Exact tensorization of arbitrary finite normalized half-clock
cylinders. One-copy quadratic positivity alone is not used as a
substitute for symmetry of the actual mixed readout matrix. -/
theorem r102_reflection_tensor_of_symmetric_square
    (μ : R→Measure (History n)) [∀ i, IsProbabilityMeasure (μ i)]
    (S : Finset ℝ) (β : ℝ)
    (hSym : ∀ i g h,r102ReflectionMatrix S β (μ i) g h=r102ReflectionMatrix S β (μ i) h g)
    (hSquare : ∀ i (F : HalfPins S n→ℝ),0≤∫ p,F (forwardRead S p)*F (reflectRead S β p) ∂μ i)
    (F : (R→HalfPins S n)→ℝ) :
    0≤∫ p,replicaReflect S β F p ∂Measure.pi μ := by
  let U := HalfPins S n
  have hp i := r102_reflection_matrix_posSemidef (μ i) S β (hSym i) (hSquare i)
  have hGram (i : R) : ∃ V : Matrix U U ℝ,r102ReflectionMatrix S β (μ i) = star V * V :=
    CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hp i).nonneg
  choose V hV using hGram
  let Q (a : R) (g j : U) : ℂ := (V a j g:ℂ)
  have hE (a : R) (g h : U) :
      (∫ p,observe (spinPath p) (replicaReflectedPlan S β g h) ∂μ a) =
        ∑ j : U,Q a g j * star (Q a h j) := by
    simp_rw [← r102_reflection_atom_eq]
    rw [integral_complex_ofReal]
    change (r102ReflectionMatrix S β (μ a) g h : ℂ)=_
    rw [hV a]
    simp only [Matrix.mul_apply,Matrix.star_apply,star_trivial,Q,Complex.star_def,
      Complex.conj_ofReal,Complex.ofReal_sum,Complex.ofReal_mul]
  have hInt (g h : R→U) :
      Integrable (fun p : R→History n=>(F g : ℂ)*(F h : ℂ)*
        ∏ a,observe (spinPath (p a)) (replicaReflectedPlan S β (g a) (h a))) (Measure.pi μ) :=
    (Integrable.fintype_prod (μ:=μ) (fun a=>obs_int _ (μ a))).const_mul _
  have hprod (g h : R→U) :
      (∫ p : R→History n,∏ a,observe (spinPath (p a)) (replicaReflectedPlan S β (g a) (h a))
        ∂Measure.pi μ) =
      ∏ a,∫ p,observe (spinPath p) (replicaReflectedPlan S β (g a) (h a)) ∂μ a :=
    integral_fintype_prod_eq_prod (ι:=R) (𝕜:=ℂ) (μ:=μ)
      (fun a p=>observe (spinPath p) (replicaReflectedPlan S β (g a) (h a)))
  have hsum : Complex.ofReal (∫ p,replicaReflect S β F p ∂Measure.pi μ) =
      ((∑ j : R→U,‖∑ g : R→U,(F g : ℂ)*replicaTensor Q g j‖^2 : ℝ):ℂ) := by
    rw [← integral_complex_ofReal]
    simp_rw [replica_reflect_expansion]
    rw [integral_finsetSum _ (fun g _=>integrable_finsetSum _ (fun h _=>hInt g h))]
    simp_rw [integral_finsetSum _ (fun h _=>hInt _ h),integral_const_mul,hprod,hE]
    exact replica_sum_gram Q F
  rw [Complex.ofReal_injective hsum]
  positivity

theorem r102_marked_finite_from_single_copy
    {Γ β a : ℝ} {K : Kern} (hΓ : 0≤Γ) (hβ : 0<β)
    (hSym : ∀ (n : ℕ) (g : Sample n) (S : Finset ℝ), (∀ t∈S,t∈Icc 0 (β/2)) →
      ∀ x y,r102ReflectionMatrix S β (clonePanelMarked Γ β a K g) x y=
        r102ReflectionMatrix S β (clonePanelMarked Γ β a K g) y x)
    (hSquare : ∀ (n : ℕ) (g : Sample n) (S : Finset ℝ), (∀ t∈S,t∈Icc 0 (β/2)) →
      ∀ F : HalfPins S n→ℝ,0≤∫ p,F (forwardRead S p)*F (reflectRead S β p)
        ∂clonePanelMarked Γ β a K g) :
    R102MarkedFiniteHalfReflection Γ β a K := by
  intro n g R _ S hS F
  let prob (_ : R) : IsProbabilityMeasure (clonePanelMarked Γ β a K g) :=
    clone_panel_marked_probability hΓ hβ a K g
  exact @r102_reflection_tensor_of_symmetric_square n R _
    (fun _=>clonePanelMarked Γ β a K g) prob S β
    (fun _=>hSym n g S hS) (fun _=>hSquare n g S hS) F

end SK
end
end
#print axioms SK.r102_reflection_matrix_posSemidef
#print axioms SK.r102_reflection_tensor_of_symmetric_square
#print axioms SK.r102_marked_finite_from_single_copy
