module

public import SKCloneMarkedFiniteTensor
public import SKR102ActualMarkedMidpointReflection

@[expose] public section


noncomputable section
open MeasureTheory Set Filter Topology Micro WardSpectral ProbabilityTheory Finset
open scoped ENNReal Classical
namespace SK

theorem r102_clone_marked_zero_correction_eq {n : ℕ} (Γ β : ℝ) (K : Kern) (g : Sample n) :
    clonePanelMarked Γ β 0 K g=tiltedPathLaw Γ β K g := rfl

theorem r102_clone_actual_pure_oscillator_one_copy {n : ℕ} {Γ β u w : ℝ}
    (hg : 0≤Γ) (hb : 0<β) (hu : 0<u) (hw : 0<w) (g : Sample n)
    {S : Finset ℝ} (hs : ∀ t∈S,t∈Icc 0 (β/2)) (F : HalfPins S n→ℝ) :
    0≤∫ p,F (forwardRead S p)*F (reflectRead S β p)
      ∂clonePanelMarked Γ β 0 (u • probeMark hb w) g := by
  by_cases hn : 0<n
  · let F' (p : ℝ→Cube n) := F (fun t=>p t.1)
    have hF : DependsAt S F' := by
      intro p q h
      exact congrArg F (funext fun t=>h t.val t.property)
    rw [r102_clone_marked_zero_correction_eq]
    exact r102_actual_positive_oscillator_half_square hn hg hb hu hw g hs hF
  · have hzero : n=0 := by omega
    subst n
    apply integral_nonneg
    intro p
    have e : forwardRead S p=reflectRead S β p := by
      funext t i
      exact Fin.elim0 i
    change 0≤F (forwardRead S p)*F (reflectRead S β p)
    rw [← e]
    exact mul_self_nonneg _

/-- For the exact single positive probe with no diagonal correction,
the checked physical one-copy square is already the one required by
the retained marked-law tensorization. Only finite mixed-pin
symmetry remains between this square and the finite replica premise. -/
theorem r102_clone_actual_pure_oscillator_replication_from_symmetry {Γ β u w : ℝ}
    (hg : 0≤Γ) (hb : 0<β) (hu : 0<u) (hw : 0<w)
    (hSym : ∀ (n : ℕ) (g : Sample n) (S : Finset ℝ), (∀ t∈S,t∈Icc 0 (β/2)) →
      ∀ x y,r102ReflectionMatrix S β (clonePanelMarked Γ β 0 (u • probeMark hb w) g) x y=
        r102ReflectionMatrix S β (clonePanelMarked Γ β 0 (u • probeMark hb w) g) y x) :
    R102MarkedFiniteHalfReflection Γ β 0 (u • probeMark hb w) :=
  r102_marked_finite_from_single_copy hg hb hSym
    (fun _ g _ hs F=>r102_clone_actual_pure_oscillator_one_copy hg hb hu hw g hs F)

end SK
#print axioms SK.r102_clone_marked_zero_correction_eq
#print axioms SK.r102_clone_actual_pure_oscillator_one_copy
#print axioms SK.r102_clone_actual_pure_oscillator_replication_from_symmetry
