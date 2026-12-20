module
public import SKReflection

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ}
variable {r : ℕ} {ι : Type} [Fintype ι] {β : ℝ}
variable (t : Fin r → Tick β) (a : Fin r → ℝ) (u : ι → Tick β) (P : (ι → ℝ) → ℝ)

def halfTimes := insert (0:ℝ) ((Finset.univ.image fun i => (t i).val) ∪
    (Finset.univ.image fun l => (u l).val))

def siteTest (k : Fin n) (f : ℝ → Cube n) :=
  P (fun l => overlap (f 0) (f (u l))) * ∑ i, a i * s (f (t i)) k

def gridForm (hb : 0 < β) (z : GridSpace β) :=
  P (fun l => readQ z (origin hb) (u l)) *
  P (fun l => readQ z (lastTick hb) (reflectTick hb (u l))) *
    ∑ i, ∑ j, a i * a j * readQ z (t i) (reflectTick hb (t j))

theorem site_dep (k : Fin n) : DependsAt (halfTimes t u) (siteTest t a u P k) := by
  intro f g e
  have z := e 0 (by simp [halfTimes])
  have w (l : ι) := e (u l) (Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ l))))
  have v (i : Fin r) := e (t i) (Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  simp only [siteTest,z,w,v]

omit [Fintype ι] in
theorem grid_form_cont (hb : 0 < β) (hp : Continuous P) : Continuous (gridForm t a u P hb) := by
  exact ((hp.comp (continuous_pi fun _ => read_cont _ _)).mul
    (hp.comp (continuous_pi fun _ => read_cont _ _))).mul
      (continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
        continuous_const.mul (read_cont _ _))

omit [Fintype ι] in
theorem site_sum (hb : 0 < β) (p : History n) :
    (∑ k : Fin n, reflectedPair β (siteTest t a u P k) p) / n =
    gridForm t a u P hb (observeGrid β p) := by
  simp only [reflectedPair,siteTest,gridForm,readQ,observeGrid,origin,lastTick,
    reflectTick,Q,sub_zero,overlap,Finset.sum_mul,Finset.mul_sum,Finset.sum_div,
    ← mul_div_assoc]
  refine Eq.trans ?_ Finset.sum_comm
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  ring


theorem site_positive (d : Cube n → ℝ) {Γ : ℝ} (hg : 0 ≤ Γ) (hb : 0 < β)
    (ht : ∀ i, (t i).val ≤ β/2) (hu : ∀ l, (u l).val ≤ β/2) :
    0 ≤ ∫ p, gridForm t a u P hb (observeGrid β p) ∂gibbsLoops d Γ β := by
  have := gibbs_probability d hg hb.le
  have h : ∀ x ∈ halfTimes t u, x ∈ Icc 0 (β/2) := by
    intro x hx
    simp only [halfTimes,Finset.mem_insert,Finset.mem_union,Finset.mem_image] at hx
    rcases hx with rfl|⟨i,_,rfl⟩|⟨l,_,rfl⟩
    · exact ⟨le_rfl,(half_pos hb).le⟩
    · exact ⟨(t i).property.1.1,ht i⟩
    · exact ⟨(u l).property.1.1,hu l⟩
  simp_rw [← site_sum]
  rw [integral_div,integral_finsetSum _ (fun k _ => pair_int (site_dep t a u P k) _ _)]
  exact div_nonneg (sum_nonneg fun k _ => finite_reflection d hg hb h (site_dep t a u P k))
    (Nat.cast_nonneg _)

theorem grid_positive {Γ : ℝ} {hg : 0 ≤ Γ} {hb : 0 < β} {μ : ProbabilityMeasure (GridSpace β)}
    (hl : GridLimit hg hb μ) (hp : Continuous P)
    (ht : ∀ i, (t i).val ≤ β/2) (hu : ∀ l, (u l).val ≤ β/2) :
    0 ≤ ∫ z, gridForm t a u P hb z ∂(μ : Measure _) := by
  obtain ⟨N,_,hN⟩ := hl.subsequence
  have c := grid_form_cont t a u P hb hp
  refine ge_of_tendsto (grid_test hN c) (Eventually.of_forall fun k => ?_)
  rw [annealed_integral hg hb.le (grid_int hg hb _ c)]
  exact integral_nonneg fun _ => site_positive t a u P _ hg hb ht hu

-- REPORTS
end SK
end
end
#check SK.site_dep
#print axioms SK.site_dep
#check SK.grid_form_cont
#print axioms SK.grid_form_cont
#check SK.site_sum
#print axioms SK.site_sum
#check SK.site_positive
#print axioms SK.site_positive
#check SK.grid_positive
#print axioms SK.grid_positive
