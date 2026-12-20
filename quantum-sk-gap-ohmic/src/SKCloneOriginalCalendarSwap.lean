module
public import SKCloneMarkedFiniteTensor

@[expose] public section
noncomputable section
open MeasureTheory Set Topology Micro WardSpectral ProbabilityTheory Finset
open scoped ENNReal Classical
namespace SK
set_option maxHeartbeats 800000

theorem r102_original_finite_mixed_half_atoms_symmetric {n : ℕ} {Γ β : ℝ}
    (hg : 0≤Γ) (hb : 0<β) (g : Sample n) {S : Finset ℝ}
    (hs : ∀ t∈S,t∈Icc 0 (β/2)) (x y : HalfPins S n) :
    r102ReflectionMatrix S β (gibbsLoops (energy g) Γ β) x y=
      r102ReflectionMatrix S β (gibbsLoops (energy g) Γ β) y x := by
  let ν := gibbsLoops (energy g) Γ β
  let V (x : HalfPins S n) := replicaHalfEvol S (energy g) Γ β x
  let Z := partition (basis (energy g) Γ) β
  have he (x y : HalfPins S n) :
      (r102ReflectionMatrix S β ν x y : ℂ) =
        (∑ q : Cube n×Cube n, V x q*star (V y q))/Z := by
    unfold r102ReflectionMatrix
    rw [← integral_complex_ofReal]
    simp_rw [r102_reflection_atom_eq]
    dsimp only [ν,V,Z,replicaReflectedPlan,replicaHalfEvol,reflectPinPlan]
    rw [mirror_trace (energy g) hg hb (test_order hb hs _ _) (test_order hb hs _ _),mixed_trace_entry]
  apply Complex.ofReal_injective
  have hh := congrArg star (he y x)
  simp only [Complex.star_def,Complex.conj_ofReal] at hh
  rw [he x y,hh]
  rw [map_div₀,map_sum]
  have hZ : star (Z:ℂ)=(Z:ℂ) := by simp
  change _ = _ / star (Z:ℂ)
  rw [hZ]
  congr 1
  apply Finset.sum_congr rfl
  intro q _
  simp only [map_mul,← Complex.star_def,star_star]
  exact mul_comm _ _

theorem r102_integral_finite_calendar_atom_expansion {n : ℕ}
    (μ : Measure (History n)) [IsFiniteMeasure μ] (β : ℝ) (S : Finset ℝ)
    (F : HalfPins S n→HalfPins S n→ℝ) :
    (∫ p,F (forwardRead S p) (reflectRead S β p) ∂μ)=
      ∑ x : HalfPins S n,∑ y : HalfPins S n,F x y*r102ReflectionMatrix S β μ x y := by
  have e (p : History n) : F (forwardRead S p) (reflectRead S β p)=
      ∑ x : HalfPins S n,∑ y : HalfPins S n,F x y*r102ReflectionAtom S β x y p := by
    unfold r102ReflectionAtom
    simp only [mul_ite,mul_one,mul_zero]
    have cond (x : HalfPins S n) :
        (∑ y : HalfPins S n,if forwardRead S p=x ∧ reflectRead S β p=y then F x y else 0)=
          if forwardRead S p=x then F x (reflectRead S β p) else 0 := by
      by_cases h : forwardRead S p=x <;> simp [h,eq_comm]
    simp_rw [cond]
    simp [eq_comm]
  simp_rw [e]
  rw [integral_finsetSum _ (fun x _=>integrable_finsetSum _ (fun y _=>
        (r102_reflection_atom_int μ S β x y).const_mul _))]
  simp_rw [integral_finsetSum _ (fun y _=>(r102_reflection_atom_int μ S β _ y).const_mul _),
    integral_const_mul]
  rfl

theorem r102_original_finite_calendar_swap {n : ℕ} {Γ β : ℝ}
    (hg : 0≤Γ) (hb : 0<β) (g : Sample n) {S : Finset ℝ}
    (hs : ∀ t∈S,t∈Icc 0 (β/2)) (F : HalfPins S n→HalfPins S n→ℝ) :
    (∫ p,F (forwardRead S p) (reflectRead S β p) ∂gibbsLoops (energy g) Γ β)=
      ∫ p,F (reflectRead S β p) (forwardRead S p) ∂gibbsLoops (energy g) Γ β := by
  let ν := gibbsLoops (energy g) Γ β
  have hp : IsProbabilityMeasure ν := gibbs_probability (energy g) hg hb.le
  change (∫ p,F (forwardRead S p) (reflectRead S β p) ∂ν)=_
  rw [r102_integral_finite_calendar_atom_expansion ν β S F,
    r102_integral_finite_calendar_atom_expansion ν β S (fun x y=>F y x)]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun x _=>Finset.sum_congr rfl (fun y _=>by
    rw [r102_original_finite_mixed_half_atoms_symmetric hg hb g hs]))

end SK
end
end
#print axioms SK.r102_original_finite_mixed_half_atoms_symmetric
#print axioms SK.r102_integral_finite_calendar_atom_expansion
#print axioms SK.r102_original_finite_calendar_swap
