module
public import SKFoldUnique

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ}
variable {Γ β : ℝ} {hg : 0 ≤ Γ} {hb : 0 < β} {μ : ProbabilityMeasure (GridSpace β)}

theorem microscopic_folding (hb : 0 < β) {c : ℝ → ℝ}
    (hc : ContinuousOn c (Icc 0 β)) (h0 : c 0 = 1)
    (hs : ∀ t ∈ Icc 0 β, c (β-t) = c t) (hp : HankelPositive β c) :
    ∃! ν, FoldedLaw β c ν := by
  let f := fun t => (Set.projIcc 0 β hb.le t).val
  have e {t} (ht : t ∈ Icc 0 β) : f t = t := by
    unfold f;rw [Set.projIcc_of_mem _ ht]
  have q : Foldable β (c ∘ f) := by
    refine ⟨hc.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      (fun x => (Set.projIcc 0 β hb.le x).property),?_,?_,?_⟩
    · exact (congrArg c (e ⟨le_rfl,hb.le⟩)).trans h0
    · intro t ht
      simp only [Function.comp_apply,e ht,e (show β-t ∈ Icc 0 β from
        ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩),hs t ht]
    intro r t a ht
    have b (i j : Fin r) : f (t i+t j) = t i+t j :=
      e ⟨add_nonneg (ht i).1 (ht j).1,by linarith [(ht i).2,(ht j).2]⟩
    simp only [hankel,Function.comp_apply,b]
    exact hp _ _ _ ht
  obtain ⟨ν,h⟩ := folding_exists hb q
  have a : FoldedLaw β c ν := ⟨h.prob,h.support,fun t ht => by
    simpa only [Function.comp_apply,e ht] using h.value t ht⟩
  exact ⟨ν,a,fun _ b => folding_unique hb b a⟩

def limitQ (Γ : ℝ) (hb : 0 < β) (z : GridSpace β) (t s : ℝ) :=
  profile Γ hb z |t-s|

theorem limitQ_cont (hg : 0 ≤ Γ) (hb : 0 < β) (z : GridSpace β) :
    Continuous (Function.uncurry (limitQ Γ hb z)) :=
  (profile_cont hg hb z).comp (continuous_fst.sub continuous_snd).abs

theorem limitQ_lip (hg : 0 ≤ Γ) (hb : 0 < β) (z : GridSpace β) (t s v : ℝ) :
    |limitQ Γ hb z t v-limitQ Γ hb z s v| ≤ 2*Γ*|t-s| ∧
    |limitQ Γ hb z v t-limitQ Γ hb z v s| ≤ 2*Γ*|t-s| := by
  unfold limitQ
  have b := abs_abs_sub_abs_le_abs_sub (t-v) (s-v)
  rw [sub_sub_sub_cancel_right] at b
  rw [abs_sub_comm v t,abs_sub_comm v s]
  have g := (profile_lip hg hb z |t-v| |s-v|).trans
    (mul_le_mul_of_nonneg_left b (by positivity))
  exact ⟨g,g⟩

theorem realization_folded (hl : GridLimit hg hb μ) :
    ∀ᵐ z ∂(μ : Measure _), GridGood Γ hb z ∧ HankelPositive β (profile Γ hb z) ∧
      ∃! ν, FoldedLaw β (profile Γ hb z) ν := by
  filter_upwards [grid_good hl,conditional_hankel hl] with z hz h
  exact ⟨hz,h,microscopic_folding hb (profile_cont hg hb z).continuousOn
    ((profile_tick hg hz (origin hb)).trans (hz.diag _))
    (fun _ ht => profile_symm hg hz ht) h⟩

-- REPORTS
end SK
end
end
#check SK.microscopic_folding
#print axioms SK.microscopic_folding
#check SK.limitQ_cont
#print axioms SK.limitQ_cont
#check SK.limitQ_lip
#print axioms SK.limitQ_lip
#check SK.realization_folded
#print axioms SK.realization_folded
