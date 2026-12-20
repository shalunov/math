module
public import SKRClock

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {Γ β a b t s u v y q : ℝ} {X D : Kern}
variable {hb : 0 < β} {w : GridSpace β}
variable {P T : Type} [MeasurableSpace P] [MeasurableSpace T]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}

abbrev SingleLoop := History 1
def cutInvariant (μ : Measure SingleLoop) (β a : ℝ) (W : SingleLoop → ℝ) : Prop :=
  ∀ l : List ℝ, (∀ t ∈ l, t ∈ Set.Icc 0 β) →
    (∫ p, W p * pinWord l p ∂μ) = ∫ p, W p * pinWord (l.map (cutAt β a)) p ∂μ

variable {ν : Measure SingleLoop} [IsProbabilityMeasure ν] {W V : SingleLoop → ℝ}

theorem cut_linear (d e : ℝ) (h : Tame W) (k : Tame V)
    (u : cutInvariant ν β a W) (v : cutInvariant ν β a V) :
    cutInvariant ν β a (fun p => d * W p + e * V p) := by
  intro l i
  have eq (r) : (∫ p, (d * W p + e * V p) * pinWord r p ∂ν) =
      d * (∫ p, W p * pinWord r p ∂ν) + e * (∫ p, V p * pinWord r p ∂ν) := by
    simp_rw [add_mul,mul_assoc]
    rw [integral_add ((tame_int (tame_mul h (pin_tame r))).const_mul _)
      ((tame_int (tame_mul k (pin_tame r))).const_mul _),integral_const_mul,integral_const_mul]
  rw [eq,eq,u l i,v l i]

theorem pin_append (l r : List ℝ) (p : History 1) :
    pinWord (l++r) p = pinWord l p * pinWord r p := by simp [pinWord]

theorem cut_insert {τ₀ : Measure T} [IsProbabilityMeasure τ₀]
    (σ : T → T) (hp : MeasurePreserving σ τ₀ τ₀)
    (A : T → List ℝ) (c : T → ℝ)
    (hi : ∀ᵐ t ∂τ₀, (∀ r ∈ A t, r ∈ Set.Icc 0 β) ∧
      A (σ t) = (A t).map (cutAt β a) ∧ c (σ t) = c t)
    (k : Tame (fun z : SingleLoop × T => c z.2 * pinWord (A z.2) z.1))
    (h : Tame W) (u : cutInvariant ν β a W) :
    cutInvariant ν β a (fun p => W p * (∫ t, c t * pinWord (A t) p ∂τ₀)) := by
  intro l i
  let Y := fun (r : List ℝ) (t : T) =>
    ∫ p, (W p * pinWord r p) * (c t * pinWord (A t) p) ∂ν
  have m (r) : Tame (Y r) :=
    tame_avg (tame_swap (tame_mul (pair_tame (tame_mul h (pin_tame r)) measurable_fst) k)) ν
  have e (r : List ℝ) : (∫ p, W p * (∫ t, c t * pinWord (A t) p ∂τ₀) * pinWord r p ∂ν) =
      ∫ t, Y r t ∂τ₀ := by
    simp_rw [mul_right_comm (W _) (∫ t, _ ∂τ₀)]
    exact weighted_swap (tame_mul h (pin_tame r)) k
  let r := l.map (cutAt β a)
  rw [e,e]
  have d : (∫ t, Y r (σ t) ∂τ₀) = ∫ t, Y r t ∂τ₀ := by
    rw [← integral_map hp.measurable.aemeasurable (m r).1.aestronglyMeasurable,hp.map_eq]
  rw [← d]
  apply integral_congr_ae
  filter_upwards [hi] with t ht
  have j := u (l++A t) (by simpa only [List.forall_mem_append] using And.intro i ht.1)
  simp only [List.map_append,pin_append,← mul_assoc] at j
  have p (x z : List ℝ) (b : ℝ) :
      (∫ p, W p * pinWord x p * (b * pinWord z p) ∂ν) =
      b * (∫ p, W p * pinWord x p * pinWord z p ∂ν) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun p => by ring)
  unfold Y
  rw [ht.2.1,ht.2.2,p,p,j]

-- REPORTS
end SK
end
end
#check SK.cut_linear
#print axioms SK.cut_linear
#check SK.pin_append
#print axioms SK.pin_append
#check SK.cut_insert
#print axioms SK.cut_insert
