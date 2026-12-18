module

public import PhysicalPair
@[expose] public section

noncomputable section
open MeasureTheory Filter Finset
namespace Paper3.PhysicalGlue
open Paper3.Labels Paper3.Cut
variable {n : ℕ}
abbrev LeftFeasible (q : Profile n) := {k : Profile n // ∀ i, k i ≤ 2*q i}

def feasibleEquiv (q : Profile n) : LeftFeasible q ≃ ((i : Fin n) → Fin (2*q i+1)) where
  toFun k i := ⟨k.val i,Nat.lt_succ_of_le (k.property i)⟩
  invFun k := ⟨fun i => (k i).val,fun i => Nat.le_of_lt_succ (k i).isLt⟩
  left_inv k := Subtype.ext rfl
  right_inv k := funext fun _ => Fin.ext rfl

instance (q : Profile n) : Fintype (LeftFeasible q) :=
  Fintype.ofEquiv _ (feasibleEquiv q).symm

def patternFeasibleEquiv (q : Profile n) :
    (Σ k : LeftFeasible q, Allocations q k.val) ≃ Pattern (Slots q) :=
  Equiv.ofBijective (fun z => asPattern z.2) ⟨by
    intro a b he
    have hh := (patternAllocationEquiv q).injective
      (show patternAllocationEquiv q ⟨a.1.val,a.2⟩ = patternAllocationEquiv q ⟨b.1.val,b.2⟩ from he)
    obtain ⟨ka,aa⟩ := a
    obtain ⟨kb,ab⟩ := b
    have hk : ka = kb := Subtype.ext (congrArg Sigma.fst hh)
    subst kb
    have he' : aa = ab := asPattern_injective he
    subst ab
    rfl,by
    intro b
    let k := fun i => (usesLeft b i).card
    let a := allocationOfPattern b
    exact ⟨⟨⟨k,allocation_feasible a⟩,a⟩,reconstitute_pattern b⟩⟩

def chosenPattern {q : Profile n} (L : ℝ) (w : Slots q → ℝ) : Pattern (Slots q) :=
  fun j => decide (w j < L)

theorem chosenPattern_on {q : Profile n} {L R : ℝ} {b : Pattern (Slots q)}
    {w : Slots q → ℝ} (h : w ∈ patternBox L R b) : chosenPattern L w = b := by
  funext j
  have hj := Set.mem_univ_pi.mp h j
  cases hb : b j
  · have hleft : ¬ w j < L := not_lt_of_ge (show L ≤ w j from (by simpa [halfOpenWindow,hb] using hj : w j ∈ Set.Icc L (L+R)).1)
    simp [chosenPattern,hleft]
  · have hleft : w j < L := (by simpa [halfOpenWindow,hb] using hj : w j ∈ Set.Ico 0 L).2
    simp [chosenPattern,hleft]

def profilePatternReward (q : Profile n) (L R : ℝ) (V : Spin n → ℝ) (x : Spin n)
    (A : (k : Profile n) → Set (OpenSlots k → ℝ))
    (B : (k : Profile n) → Set (OpenSlots (fun i => 2*q i-k i) → ℝ))
    (p : Pattern (Slots q)) (w : Slots q → ℝ) : ℝ :=
  let z := (patternFeasibleEquiv q).symm p
  (A z.1.val).indicator (fun _ => (1:ℝ)) (extractLeft z.2 w) *
    (B z.1.val).indicator (fun _ => (1:ℝ)) (extractRight z.2 L w) *
      Real.exp (actionV (L+R) V (pack x q (nest q w)))

def selectedProfileReward (q : Profile n) (L R : ℝ) (V : Spin n → ℝ) (x : Spin n)
    (A : (k : Profile n) → Set (OpenSlots k → ℝ))
    (B : (k : Profile n) → Set (OpenSlots (fun i => 2*q i-k i) → ℝ))
    (w : Slots q → ℝ) : ℝ :=
  profilePatternReward q L R V x A B (chosenPattern L w) w

theorem patternReward_to_cell {q : Profile n} (L R : ℝ) (V : Spin n → ℝ) (x : Spin n)
    (A : (k : Profile n) → Set (OpenSlots k → ℝ))
    (B : (k : Profile n) → Set (OpenSlots (fun i => 2*q i-k i) → ℝ))
    (z : Σ k : LeftFeasible q, Allocations q k.val) :
    (∫ w in patternBox L R ((patternFeasibleEquiv q) z),
      profilePatternReward q L R V x A B ((patternFeasibleEquiv q) z) w
        ∂Latest.rect (Slots q) (L+R)) =
    cellWithLocalTests z.2 L R V x (A z.1.val) (B z.1.val) := by
  unfold profilePatternReward cellWithLocalTests
  dsimp only
  rw [Measure.restrict_congr_set (closed_box_eq_ae L R (L+R) _)]
  have he : (patternFeasibleEquiv q).symm ((patternFeasibleEquiv q) z) = z :=
    (patternFeasibleEquiv q).symm_apply_apply z
  rw [he]
  rfl

theorem selectedProfile_integrable (q : Profile n) (L R : ℝ) (V : Spin n → ℝ) (x : Spin n)
    {A : (k : Profile n) → Set (OpenSlots k → ℝ)}
    {B : (k : Profile n) → Set (OpenSlots (fun i => 2*q i-k i) → ℝ)}
    (hA : ∀ k, MeasurableSet (A k)) (hB : ∀ k, MeasurableSet (B k)) (h : 0 ≤ L+R) :
    Integrable (selectedProfileReward q L R V x A B) (Latest.rect (Slots q) (L+R)) := by
  let μ := Latest.rect (Slots q) (L+R)
  haveI : IsFiniteMeasure μ := by unfold μ Latest.rect Latest.timeLaw; infer_instance
  have hm (p : Pattern (Slots q)) : Measurable (profilePatternReward q L R V x A B p) := by
    let z := (patternFeasibleEquiv q).symm p
    have ha : Measurable (extractLeft z.2) := measurable_pi_lambda _ fun _ => measurable_pi_apply _
    have hb : Measurable (extractRight z.2 L) :=
      measurable_pi_lambda _ fun _ => (measurable_pi_apply _).sub_const _
    exact (((measurable_const.indicator (hA _)).comp ha).mul ((measurable_const.indicator (hB _)).comp hb)).mul
      ((measurable_actionV V _).exp.comp ((pack_meas _ _).comp (nest_meas _)))
  have hc : Measurable (chosenPattern L : (Slots q → ℝ) → Pattern (Slots q)) := by
    apply measurable_pi_lambda
    intro j
    have he : (fun w : Slots q → ℝ => chosenPattern L w j) =
        (fun w : Slots q → ℝ => if w j < L then true else false) := by
      funext w; by_cases h : w j < L <;> simp [chosenPattern,h]
    rw [he]
    exact Measurable.ite (measurableSet_lt (measurable_pi_apply j) measurable_const)
      measurable_const measurable_const
  have hs : Measurable (selectedProfileReward q L R V x A B) :=
    (measurable_from_prod_countable_right
      (f:=fun z : Pattern (Slots q) × (Slots q → ℝ) => profilePatternReward q L R V x A B z.1 z.2)
        hm).comp (hc.prodMk measurable_id)
  apply Integrable.of_bound (μ:=μ) hs.aestronglyMeasurable (Real.exp (‖V‖*(L+R)))
  apply ae_of_all
  intro w
  let z := (patternFeasibleEquiv q).symm (chosenPattern L w)
  by_cases ha : extractLeft z.2 w ∈ A z.1.val <;>
    by_cases hb : extractRight z.2 L w ∈ B z.1.val
  · simp only [selectedProfileReward,profilePatternReward]
    change ‖(A z.1.val).indicator (fun _ => 1) (extractLeft z.2 w) *
        (B z.1.val).indicator (fun _ => 1) (extractRight z.2 L w) *
        Real.exp (actionV (L+R) V (pack x q (nest q w)))‖ ≤ _
    simp only [Set.indicator_of_mem ha,Set.indicator_of_mem hb,one_mul,Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _),Real.exp_le_exp]
    exact (le_abs_self _).trans (action_boundV V _ h)
  · simpa [selectedProfileReward,profilePatternReward,z,ha,hb] using (Real.exp_pos (‖V‖*(L+R))).le
  · simpa [selectedProfileReward,profilePatternReward,z,ha,hb] using (Real.exp_pos (‖V‖*(L+R))).le
  · simpa [selectedProfileReward,profilePatternReward,z,ha,hb] using (Real.exp_pos (‖V‖*(L+R))).le

/-- All left count profiles are now summed: exact finite gluing of an entire original closed
    per-site count box, with open tests on arbitrary left and right counts. -/
theorem full_closed_profile_glue (q : Profile n) (V : Spin n → ℝ) (x : Spin n)
    {L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R)
    {A : (k : Profile n) → Set (OpenSlots k → ℝ)}
    {B : (k : Profile n) → Set (OpenSlots (fun i => 2*q i-k i) → ℝ)}
    (hA : ∀ k, MeasurableSet (A k)) (hB : ∀ k, MeasurableSet (B k)) :
    (∫ w, selectedProfileReward q L R V x A B w ∂Latest.rect (Slots q) (L+R)) / symmetryFactor q =
      ∑ k : LeftFeasible q,
        ((∏ i, ((k.val i).factorial:ℝ))*(∏ i, ((2*q i-k.val i).factorial:ℝ)))⁻¹ *
        ((∫ u in A k.val, Real.exp (work V (fun j : OpenSlots k.val => j.1) x L u) ∂Latest.rect _ L) *
        (∫ v in B k.val, Real.exp (work V (fun j : OpenSlots (fun i => 2*q i-k.val i) => j.1)
             (finalSpin (fun j : OpenSlots k.val => j.1) x) R v) ∂Latest.rect _ R)) := by
  rw [integral_by_pattern hL hR (selectedProfile_integrable q L R V x hA hB (add_nonneg hL hR))]
  have hh (p : Pattern (Slots q)) :
      (∫ w in patternBox L R p, selectedProfileReward q L R V x A B w ∂Latest.rect (Slots q) (L+R)) =
      ∫ w in patternBox L R p, profilePatternReward q L R V x A B p w ∂Latest.rect (Slots q) (L+R) := by
    apply setIntegral_congr_fun (pattern_meas L R p)
    intro w hw
    unfold selectedProfileReward
    rw [chosenPattern_on hw]
  simp_rw [hh]
  rw [← (patternFeasibleEquiv q).sum_comp]
  simp_rw [patternReward_to_cell L R V x A B]
  rw [Fintype.sum_sigma, sum_div]
  apply sum_congr rfl
  intro k _
  exact grouped_profile_cell k.property V x hL hR (hA _) (hB _)

#print axioms patternFeasibleEquiv
#print axioms full_closed_profile_glue
end Paper3.PhysicalGlue

