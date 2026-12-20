module
public import SKBlockCriterion

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

def white (ι : Type) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 1

instance whiteProb (ι : Type) [Fintype ι] : IsProbabilityMeasure (white ι) := by
  unfold white
  infer_instance

variable {ι : Type} [Fintype ι]

theorem white_int (e : ι) : Integrable (fun g : ι → ℝ => g e) (white ι) := by
  have h : MemLp id 2 (gaussianReal 0 1) := by
    simpa using (memLp_id_gaussianReal (μ := 0) (v := 1) 2)
  exact (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) e).integrable_comp_of_integrable (h.integrable (by norm_num))


def reseed (e : ι) (p : (ι → ℝ) × ℝ) : (ι → ℝ) :=
  fun i => if i = e then p.2 else p.1 i

theorem reseed_law (e : ι) :
    MeasurePreserving (reseed e) ((white ι).prod (gaussianReal 0 1)) (white ι) := by
  have hm : Measurable (reseed e) := by
    apply measurable_pi_lambda
    intro i;unfold reseed;split <;> fun_prop
  refine ⟨hm,Eq.symm (Measure.pi_eq fun s hs => ?_)⟩
  let r := fun i => if i = e then (Set.univ : Set ℝ) else s i
  have he : (reseed e ⁻¹' Set.univ.pi s) = (Set.univ.pi r) ×ˢ (s e) := by
    ext p
    simp only [Set.mem_preimage,Set.mem_prod,Set.mem_univ_pi,reseed,r]
    constructor
    · intro h
      refine ⟨fun i => ?_,by simpa using h e⟩
      by_cases hi : i = e
      · simp [hi]
      · simpa [hi] using h i
    · rintro ⟨h,g⟩ i
      by_cases hi : i = e
      · simpa [hi] using g
      · simpa [hi] using h i
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs),he,Measure.prod_prod,white,Measure.pi_pi]
  conv_rhs => rw [← Finset.prod_erase_mul _ _ (mem_univ e)]
  rw [← Finset.prod_erase_mul _ (fun i => gaussianReal 0 1 (r i)) (mem_univ e)]
  simp only [show r e = Set.univ by simp [r],measure_univ,mul_one]
  congr 1
  apply prod_congr rfl
  intro i hi
  simp [r,(mem_erase.mp hi).1]

theorem reseed_int (e : ι) {f : (ι → ℝ) → ℝ} (h : Integrable f (white ι)) :
    (∫ J, f J ∂white ι) =
      ∫ J, ∫ x, f (reseed e (J,x)) ∂gaussianReal 0 1 ∂white ι := by
  have hm := reseed_law e
  have ha := h.aestronglyMeasurable
  rw [← hm.map_eq] at ha
  exact (show (∫ J, f J ∂white ι) =
    ∫ p, (f ∘ reseed e) p ∂(white ι).prod (gaussianReal 0 1) by
      simpa only [hm.map_eq,Function.comp_apply] using integral_map hm.measurable.aemeasurable ha).trans
    (integral_prod _ (hm.integrable_comp_of_integrable h))


theorem white_parts (e : ι) {f g : (ι → ℝ) → ℝ}
    (df : ∀ J x, HasDerivAt (fun t => f (reseed e (J,t))) (g (reseed e (J,x))) x)
    (hf : Integrable f (white ι)) (hg : Integrable g (white ι))
    (hp : Integrable (fun J => J e * f J) (white ι)) :
    (∫ J, J e * f J ∂white ι) = ∫ J, g J ∂white ι := by
  have hm := reseed_law e
  rw [reseed_int e hp,reseed_int e hg]
  apply integral_congr_ae
  filter_upwards [(hm.integrable_comp_of_integrable hf).prod_right_ae,
    (hm.integrable_comp_of_integrable hg).prod_right_ae,
    (hm.integrable_comp_of_integrable hp).prod_right_ae] with J a b c
  have u (x : ℝ) : reseed e (J,x) e = x := if_pos rfl
  simp only [Function.comp_apply,u] at a b c ⊢
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,← integral_complex_ofReal]
  have d := c.ofReal (𝕜 := ℂ)
  change Integrable (fun x => ((x * f (reseed e (J,x)) : ℝ) : ℂ)) (gaussianReal 0 1) at d
  simp only [Complex.ofReal_mul] at d ⊢
  exact stein (fun x => (df J x).ofReal_comp) a.ofReal b.ofReal d

theorem white_pair (ι κ : Type) [Fintype ι] [Fintype κ] :
    MeasurePreserving (fun g : ι ⊕ κ → ℝ => (g ∘ Sum.inl, g ∘ Sum.inr))
      (white (ι ⊕ κ)) ((white ι).prod (white κ)) :=
  measurePreserving_sumPiEquivProdPi (X := fun _ : ι ⊕ κ => ℝ)
    (fun _ => gaussianReal 0 1)

-- REPORTS
end SK
end
end
#check SK.white_int
#print axioms SK.white_int
#check SK.reseed_law
#print axioms SK.reseed_law
#check SK.reseed_int
#print axioms SK.reseed_int
#check SK.white_parts
#print axioms SK.white_parts
#check SK.white_pair
#print axioms SK.white_pair
