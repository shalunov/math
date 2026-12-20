module
public import SKReplicaWeightedReflection

@[expose] public section
noncomputable section
open Set Finset BigOperators MeasureTheory Filter Topology Micro
open scoped Classical
namespace SK

variable {I R Ω : Type*} [Fintype I] [Fintype R] {n : ℕ}

def reflectPanelQuad (b : I→ℝ) (x : I×I→ℝ) : ℝ :=
  ∑ i,∑ j,b i*b j*x (i,j)

def negativePartReal (x : ℝ) : ℝ := max 0 (-x)

theorem negative_reflection_witness (x : ℝ) :
    (negativePartReal x)^2*x = -(negativePartReal x)^3 := by
  by_cases h : 0≤x
  · simp [negativePartReal,max_eq_left (neg_nonpos.mpr h)]
  · rw [negativePartReal,max_eq_right (neg_nonneg.mpr (le_of_not_ge h))]
    ring

theorem ae_reflection_from_self_test [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω→ℝ}
    (hI : Integrable (fun z=>(negativePartReal (X z))^3) μ)
    (h : 0≤∫ z,(negativePartReal (X z))^2*X z ∂μ) :
    ∀ᵐ z ∂μ,0≤X z := by
  simp_rw [negative_reflection_witness] at h
  rw [integral_neg] at h
  have h0 : (∫ z,(negativePartReal (X z))^3 ∂μ)=0 :=
    le_antisymm (neg_nonneg.mp h) (integral_nonneg fun z=>pow_nonneg (le_max_left _ _) _)
  have he := (integral_eq_zero_iff_of_nonneg (fun z=>pow_nonneg (le_max_left _ _) _) hI).mp h0
  filter_upwards [he] with z hz
  have h0z : (max 0 (-X z))^3=0 := hz
  have hh : max 0 (-X z)=0 := by
    by_contra ne
    exact pow_ne_zero _ ne h0z
  exact neg_nonpos.mp ((le_max_right 0 (-X z)).trans hh.le)

def reflectedFold (β t : ℝ) : ℝ := min t (β-t)

def midpointPanelPins (β : ℝ) (u : I→ℝ) : Finset ℝ :=
  insert 0 ((Finset.univ.image u) ∪ (Finset.univ.image (fun p : I×I=>reflectedFold β (u p.1+u p.2))))

theorem midpointPanelPins_half {β : ℝ} (hb : 0≤β) {u : I→ℝ}
    (hu : ∀ i,u i∈Icc 0 (β/2)) :
    ∀ t∈midpointPanelPins β u,t∈Icc 0 (β/2) := by
  intro t ht
  unfold midpointPanelPins at ht
  rcases Finset.mem_insert.mp ht with h|h
  · subst t
    exact ⟨le_rfl,by positivity⟩
  · rcases Finset.mem_union.mp h with h|h
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact hu i
    · obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp h
      have h1 := (hu p.1).1
      have h2 := (hu p.2).1
      have h3 := (hu p.1).2
      have h4 := (hu p.2).2
      unfold reflectedFold
      constructor
      · exact le_min (add_nonneg h1 h2) (by linarith)
      · by_cases ht : u p.1+u p.2≤β/2
        · exact (min_le_left _ _).trans ht
        · exact (min_le_right _ _).trans (by linarith)


def midpointPanelOrdinaryPin (β : ℝ) (u : I→ℝ) (i : I) : ↥(midpointPanelPins β u) :=
  ⟨u i,by simp [midpointPanelPins]⟩

def midpointPanelZeroPin (β : ℝ) (u : I→ℝ) : ↥(midpointPanelPins β u) :=
  ⟨0,mem_insert_self _ _⟩

def midpointPanelFoldPin (β : ℝ) (u : I→ℝ) (p : I×I) : ↥(midpointPanelPins β u) :=
  ⟨reflectedFold β (u p.1+u p.2),mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ (mem_univ p)))⟩

/-- The observable on the first half that reconstructs the
    reflected form after stationarity and static cross-block passage.
    Each self block uses the folded self lag; a cross block reads
    the two original anchor spins at zero. -/
def recoverMidpointPanel (β : ℝ) (u : I→ℝ) (r : I→R)
    (p : R→HalfPins (midpointPanelPins β u) n) (j : I×I) : ℝ :=
  overlap (p (r j.1) (midpointPanelZeroPin β u))
    (p (r j.2) (if r j.1=r j.2 then midpointPanelFoldPin β u j else midpointPanelZeroPin β u))

def midpointWitness (β : ℝ) (u : I→ℝ) (r : I→R) (b : I→ℝ)
    (p : R→HalfPins (midpointPanelPins β u) n) : ℝ :=
  negativePartReal (reflectPanelQuad b (recoverMidpointPanel β u r p))

def originalMarkedReflectTest (Γ β : ℝ) (u : I→ℝ) (r : I→R) (b : I→ℝ)
    (n : ℕ) : ℝ :=
  ∫ g : Sample n, ∫ p : R→History n,
    midpointWitness β u r b (fun a=>forwardRead (midpointPanelPins β u) (p a)) *
    midpointWitness β u r b (fun a=>reflectRead (midpointPanelPins β u) β (p a)) *
    reflectedReplicaQuadratic β u r b p ∂Measure.pi (fun _ : R=>gibbsLoops (energy g) Γ β)
    ∂disorder n

/-- The exact original annealed finite-volume quantity for the
    negative-part test. Both weights read actual reflected halves. -/
theorem original_marked_reflect_test_nonneg {β Γ : ℝ} (hg : 0≤Γ) (hb : 0<β)
    (u : I→ℝ) (hu : ∀ i,u i∈Icc 0 (β/2)) (r : I→R) (b : I→ℝ) (n : ℕ) :
    0≤originalMarkedReflectTest Γ β u r b n := by
  unfold originalMarkedReflectTest
  apply integral_nonneg
  intro g
  exact actual_weighted_replica_reflection (energy g) hg hb (midpointPanelPins_half hb.le hu)
    (midpointPanelOrdinaryPin β u) r b (midpointWitness β u r b)

/-- Conditional reflected positivity from the precise joint
    continuum limit of the three original empirical panels. No
    positivity hypothesis is imposed on the limiting marked form. -/
theorem original_marked_reflect_extract [MeasurableSpace Ω] {μ : Measure Ω}
    {Γ β : ℝ} (hg : 0≤Γ) (hb : 0<β)
    (u : I→ℝ) (hu : ∀ i,u i∈Icc 0 (β/2)) (r : I→R) (b : I→ℝ)
    (N : ℕ→ℕ) (B : Ω→I×I→ℝ)
    (hI : Integrable (fun z=>(negativePartReal (reflectPanelQuad b (B z)))^3) μ)
    (hL : Tendsto (fun k=>originalMarkedReflectTest Γ β u r b (N k)) atTop
      (𝓝 (∫ z,(negativePartReal (reflectPanelQuad b (B z)))^2*reflectPanelQuad b (B z) ∂μ))) :
    ∀ᵐ z ∂μ,0≤reflectPanelQuad b (B z) := by
  apply ae_reflection_from_self_test hI
  exact ge_of_tendsto' hL (fun k=>original_marked_reflect_test_nonneg hg hb u hu r b (N k))

end SK
end
end
#print axioms SK.original_marked_reflect_test_nonneg
#print axioms SK.original_marked_reflect_extract
