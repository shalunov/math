module
public import SKPressureContact
public import Mathlib.Analysis.Convex.Deriv

@[expose] public section
namespace SKPressureContact
noncomputable section
open Set
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Read the pressure formula in the order in which the continuum net supplies it. -/
theorem dual_isLUB_of_trial (S : Set E) (C : S → ℝ) (F : E → ℝ) (K : E) (a P : ℝ)
    (rep : ∀ x, IsLUB (range (marked S C x)) (F x))
    (ha : 0 ≤ a) (A : Set E) (hS : S ⊆ A) (hp : IsLUB (trial F K a '' A) P) :
    IsLUB (range (dual S C K a)) P := by
  constructor
  · rintro _ ⟨d,rfl⟩
    exact (dual_le_trial S C F K a rep d).trans (hp.1 ⟨(d:E),hS d.property,rfl⟩)
  · intro b hb
    apply hp.2
    rintro _ ⟨D,_,rfl⟩
    exact trial_le S C F K a b rep ha (fun d => hb (mem_range_self d)) D

def dualValues (F : E → ℝ) (d : E) : Set ℝ := range (fun x => ⟪x,d⟫_ℝ - F x)
def effDom (F : E → ℝ) : Set E := {d | BddAbove (dualValues F d)}
def conj (F : E → ℝ) (d : effDom F) : ℝ := sSup (dualValues F (d:E))

/-- Convexity and two-sided line derivatives provide the global tangent inequality. -/
theorem supporting_tangent (F : E → ℝ) (hc : ConvexOn ℝ univ F) (x g : E)
    (hg : ∀ v, HasDerivAt (fun t : ℝ => F (x+t • v)) ⟪v,g⟫_ℝ 0) (y : E) :
    ⟪y-x,g⟫_ℝ ≤ F y - F x := by
  let l := AffineMap.lineMap (k := ℝ) x y
  have hconv : ConvexOn ℝ univ (F ∘ l) := by
    simpa using hc.comp_affineMap l
  have hdiff : HasDerivAt (F ∘ l) ⟪y-x,g⟫_ℝ 0 := by
    simpa only [l,Function.comp_def,AffineMap.lineMap_apply_module',add_comm] using hg (y-x)
  have h := hconv.le_slope_of_hasDerivAt (Set.mem_univ (0:ℝ)) (Set.mem_univ (1:ℝ))
    zero_lt_one hdiff
  simpa [l, slope_def_field] using h

/-- True conjugate: convex differentiability implies biconjugacy and genuine
    attainment of the inner supremum at the gradient; no blanket biconjugacy
    assumption is needed for the paper's differentiable corrected pressure. -/
theorem biconjugate_at (F : E → ℝ) (hc : ConvexOn ℝ univ F) (x g : E)
    (hg : ∀ v, HasDerivAt (fun t : ℝ => F (x+t • v)) ⟪v,g⟫_ℝ 0) :
    IsGreatest (range (marked (effDom F) (conj F) x)) (F x) := by
  have hu : ⟪x,g⟫_ℝ - F x ∈ upperBounds (dualValues F g) := by
    rintro _ ⟨y,rfl⟩
    have h := supporting_tangent F hc x g hg y
    rw [inner_sub_left] at h
    linarith
  let d : effDom F := ⟨g, ⟨_,hu⟩⟩
  have hbest : conj F d = ⟪x,g⟫_ℝ - F x := by
    apply le_antisymm
    · exact csSup_le ⟨_,mem_range_self x⟩ hu
    · exact le_csSup d.property (mem_range_self x)
  constructor
  · refine ⟨d,?_⟩
    unfold marked
    rw [hbest]
    change ⟪x,g⟫_ℝ - (⟪x,g⟫_ℝ - F x) = F x
    ring
  · rintro _ ⟨k,rfl⟩
    have hk : ⟪x,(k:E)⟫_ℝ - F x ≤ conj F k := le_csSup k.property (mem_range_self x)
    unfold marked
    linarith

theorem physical_envelope_adapter (F : E → ℝ) (hc : ConvexOn ℝ univ F)
    (grad : E → E) (hg : ∀ x v, HasDerivAt (fun t : ℝ => F (x+t • v)) ⟪v,grad x⟫_ℝ 0)
    (K : E) (a P : ℝ) (ha : 0 ≤ a) (A : Set E) (hS : effDom F ⊆ A)
    (hp : IsLUB (trial F K a '' A) P) : IsLUB (range (dual (effDom F) (conj F) K a)) P :=
  dual_isLUB_of_trial _ _ _ _ _ _ (fun x => (biconjugate_at F hc x (grad x) (hg x)).isLUB)
    ha A hS hp

/-- Conversely, a trial attaining P cannot have a different maximizing dual point:
    the positive quadratic mismatch would contradict the pressure bound. -/
theorem global_trial_attainer (S : Set E) (C : S → ℝ) (F : E → ℝ) (K : E) (a P : ℝ)
    (ha : 0 < a) (hp : ∀ d, dual S C K a d ≤ P) (D : E)
    (h : trial F K a D = P)
    (hm : F (K+(2*a) • D) ∈ range (marked S C (K+(2*a) • D))) :
    ∃ d : S, (d:E) = D ∧ dual S C K a d = P := by
  obtain ⟨d,hd⟩ := hm
  have hh := joint_defect S C K a D d
  rw [hd] at hh
  change F (K+(2*a) • D) - a*‖D‖^2 = P at h
  rw [h] at hh
  have hprod : a*‖(d:E)-D‖^2 = 0 := by
    apply le_antisymm
    · linarith [hp d]
    · exact mul_nonneg ha.le (sq_nonneg _)
  have hz := (mul_eq_zero.mp hprod).resolve_left ha.ne'
  have hdist : ‖(d:E)-D‖ = 0 := by nlinarith
  exact ⟨d,sub_eq_zero.mp (norm_eq_zero.mp hdist),by linarith⟩


end
end SKPressureContact
end
#check SKPressureContact.dual_isLUB_of_trial
#print axioms SKPressureContact.dual_isLUB_of_trial
#check SKPressureContact.supporting_tangent
#print axioms SKPressureContact.supporting_tangent
#check SKPressureContact.biconjugate_at
#print axioms SKPressureContact.biconjugate_at
#check SKPressureContact.physical_envelope_adapter
#print axioms SKPressureContact.physical_envelope_adapter
#check SKPressureContact.global_trial_attainer
#print axioms SKPressureContact.global_trial_attainer
