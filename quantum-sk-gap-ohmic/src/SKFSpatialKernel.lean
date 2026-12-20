module
public import SKFCellVariance

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l b : ℕ} {Γ β γ p d a s t u v B C : ℝ} {X D : Kern}
variable {α : Measure ↥Band} {w r : ℕ → ℝ} {c : LeafCode m}
variable {I J P : Type} [Fintype I] [Fintype J] [MeasurableSpace P]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}
variable {F G : ℝ → ℝ}
variable {q : ℝ} {z : ↥Band} {hb : 0 < β}


def spatialLaw (F : ℝ → ℝ) (d s x : ℝ) :=
  (heatDraw F d s x).map (fun z => x+s*z)

theorem spatial_prob (h : controlledLog C F) (d s x : ℝ) : IsProbabilityMeasure (spatialLaw F d s x) := by
  have := heat_draw_prob h d s x
  exact Measure.isProbabilityMeasure_map (by fun_prop : AEMeasurable (fun z : ℝ => x+s*z) _)

theorem spatial_integral (g : Measurable G) (F : ℝ → ℝ) (d s x : ℝ) :
    (∫ y, G y ∂spatialLaw F d s x) = transportCell F d s G x :=
  integral_map (by fun_prop : AEMeasurable (fun z : ℝ => x+s*z) _) g.aestronglyMeasurable

theorem spatial_meas (h : controlledLog C F) (p : 0 ≤ d) (s : ℝ) :
    Measurable (spatialLaw F d s) := by
  apply Measure.measurable_of_measurable_coe
  intro S hs
  have e (x) : spatialLaw F d s x S =
      ENNReal.ofReal (transportCell F d s (S.indicator 1) x) := by
    have := spatial_prob h d s x
    rw [←spatial_integral (measurable_one.indicator hs),integral_indicator_one hs,
      measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  simp_rw [e]
  exact (heat_test_meas h (measurable_one.indicator hs) p s).ennreal_ofReal

def advance (F : ℝ → ℝ) (d s : ℝ) (μ : Measure ℝ) := μ.bind (spatialLaw F d s)

theorem advance_facts (h : controlledLog C F) (p : 0 ≤ d) (s : ℝ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (advance F d s μ) ∧ ∀ G : ℝ → ℝ, Tame G →
      (∫ y, G y ∂advance F d s μ) = ∫ x, transportCell F d s G x ∂μ := by
  let K : Kernel ℝ ℝ := ⟨spatialLaw F d s,spatial_meas h p s⟩
  have : IsMarkovKernel K := ⟨spatial_prob h d s⟩
  have e : advance F d s μ = (μ.compProd K).map Prod.snd := (Measure.snd_compProd μ K).symm
  rw [e]
  refine ⟨Measure.isProbabilityMeasure_map measurable_snd.aemeasurable,fun G g => ?_⟩
  have i : Integrable (fun z : ℝ × ℝ => G z.2) (μ.compProd K) := by
    obtain ⟨m,b,v⟩ := g
    exact tame_int ⟨m.comp measurable_snd,b,fun _ => v _⟩
  rw [integral_map measurable_snd.aemeasurable g.1.aestronglyMeasurable,Measure.integral_compProd i]
  exact integral_congr_ae (Eventually.of_forall fun x => spatial_integral g.1 _ _ _ x)

def march (w : ℕ → ℝ) (s : ℝ) : ℕ → (ℝ → ℝ) → Measure ℝ :=
  Nat.rec (motive:=fun _ => (ℝ → ℝ) → Measure ℝ) (fun _ => Measure.dirac 0)
    fun i prev F => advance F (w i) s (prev (massStep (w i) s F))

theorem march_succ (w : ℕ → ℝ) (s : ℝ) (i : ℕ) (F : ℝ → ℝ) :
    march w s (i+1) F = advance F (w i) s (march w s i (massStep (w i) s F)) := rfl

theorem march_prob (h : controlledLog C F) (p : ∀ j, 0 ≤ w j) (s : ℝ) (i : ℕ) :
    IsProbabilityMeasure (march w s i F) := by
  induction i generalizing C F with
  | zero => change IsProbabilityMeasure (Measure.dirac (0:ℝ));infer_instance
  | succ n ih =>
    have := ih (heat_step_bound h s (p n))
    exact (advance_facts h (p n) s (march w s n (massStep (w n) s F))).1
-- REPORTS
end SK
end
end
#check SK.spatial_prob
#print axioms SK.spatial_prob
#check SK.spatial_integral
#print axioms SK.spatial_integral
#check SK.spatial_meas
#print axioms SK.spatial_meas
#check SK.advance_facts
#print axioms SK.advance_facts
#check SK.march_succ
#print axioms SK.march_succ
#check SK.march_prob
#print axioms SK.march_prob
