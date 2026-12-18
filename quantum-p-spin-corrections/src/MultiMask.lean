module

public import OpenFullProfile
public import PhysicalOpen
@[expose] public section

noncomputable section
open MeasureTheory Filter Finset Matrix
namespace Paper3.OpenGlue
open Paper3.PhysicalGlue Paper3.Labels
variable {n : ℕ}

def splitTest {q : Profile n} (L : ℝ)
    (A : (k : Profile n) → Set (OpenSlots k → ℝ))
    (B : (k : Profile n) → Set (OpenSlots (fun i => q i-k i) → ℝ)) :
    Set (OpenSlots q → ℝ) :=
  {w | let z := (patternFeasibleEquiv q).symm (chosenPattern L w)
       extractLeft z.2 w ∈ A z.1.val ∧ extractRight z.2 L w ∈ B z.1.val}

theorem splitTest_meas {q : Profile n} (L : ℝ)
    {A : (k : Profile n) → Set (OpenSlots k → ℝ)}
    {B : (k : Profile n) → Set (OpenSlots (fun i => q i-k i) → ℝ)}
    (hA : ∀ k, MeasurableSet (A k)) (hB : ∀ k, MeasurableSet (B k)) :
    MeasurableSet (splitTest L A B) := by
  let E (b : Pattern (OpenSlots q)) : Set (OpenSlots q → ℝ) :=
    let z := (patternFeasibleEquiv q).symm b
    (extractLeft z.2 ⁻¹' A z.1.val) ∩ (extractRight z.2 L ⁻¹' B z.1.val)
  have he : splitTest L A B = ⋃ b : Pattern (OpenSlots q), (chosenPattern L ⁻¹' {b}) ∩ E b := by
    ext w
    simp [splitTest,E]
  have hc : Measurable (chosenPattern L : (OpenSlots q → ℝ) → Pattern (OpenSlots q)) := by
    apply measurable_pi_lambda
    intro j
    have hp : (fun w : OpenSlots q → ℝ => chosenPattern L w j) =
        (fun w : OpenSlots q → ℝ => if w j < L then true else false) := by
      funext w; by_cases h : w j < L <;> simp [chosenPattern,h]
    rw [hp]
    exact Measurable.ite (measurableSet_lt (measurable_pi_apply j) measurable_const)
      measurable_const measurable_const
  rw [he]
  apply MeasurableSet.iUnion
  intro b
  let z := (patternFeasibleEquiv q).symm b
  have ha : Measurable (extractLeft z.2) := measurable_pi_lambda _ fun _ => measurable_pi_apply _
  have hb : Measurable (extractRight z.2 L) :=
    measurable_pi_lambda _ fun _ => (measurable_pi_apply _).sub_const _
  exact ((measurableSet_singleton b).preimage hc).inter
    (((hA _).preimage ha).inter ((hB _).preimage hb))

theorem splitTest_indicator {q : Profile n} (L R : ℝ) (V : Spin n → ℝ) (x : Spin n)
    (A : (k : Profile n) → Set (OpenSlots k → ℝ))
    (B : (k : Profile n) → Set (OpenSlots (fun i => q i-k i) → ℝ)) :
    (splitTest L A B).indicator (fun w => Real.exp (work V (site q) x (L+R) w)) =
      selectedProfileReward q L R V x A B := by
  funext w
  let z := (patternFeasibleEquiv q).symm (chosenPattern L w)
  by_cases ha : extractLeft z.2 w ∈ A z.1.val <;> by_cases hb : extractRight z.2 L w ∈ B z.1.val <;>
    simp [splitTest,selectedProfileReward,profilePatternReward,z,ha,hb]

/-- Actual consecutive clock test on m+1 blocks. No new sign is sampled at a cut:
    the continuation starts from the actual terminal spin of its preceding open block. -/
def consecutiveMask (p : ℕ) (δ α η : ℝ) (m : ℕ) (q : Profile n) (x y : Spin n) :
    Set (OpenSlots q → ℝ) :=
  match m with
  | 0 => frozenBlockMask p δ α η q x y
  | m+1 => splitTest δ
      (fun k => frozenBlockMask p δ α η k x (finalSpin (site k) x))
      (fun k => consecutiveMask p δ α η m (fun i => q i-k i) (finalSpin (site k) x) y)

theorem consecutiveMask_meas (p : ℕ) (δ α η : ℝ) (m : ℕ) (q : Profile n) (x y : Spin n) :
    MeasurableSet (consecutiveMask p δ α η m q x y) := by
  induction m generalizing q x y with
  | zero => exact frozenBlockMask_meas p δ α η q x y
  | succ m hm =>
    unfold consecutiveMask
    exact splitTest_meas δ (fun k => frozenBlockMask_meas p δ α η k x _)
      (fun k => hm _ _ _)

/-- Splitting the first block of a finite actual open path with any number of remaining blocks. -/
theorem consecutive_first_cut (p : ℕ) (V : Spin n → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (α η : ℝ)
    (m : ℕ) (q : Profile n) (x y : Spin n) :
    (∫ w in consecutiveMask p δ α η (m+1) q x y,
      Real.exp (work V (site q) x (((m:ℝ)+2)*δ) w) ∂Latest.rect (OpenSlots q) (((m:ℝ)+2)*δ)) / profileFactor q =
    ∑ k : LeftFeasible q, (profileFactor k.val * profileFactor (fun i => q i-k.val i))⁻¹ *
      ((∫ u in frozenBlockMask p δ α η k.val x (finalSpin (site k.val) x),
          Real.exp (work V (site k.val) x δ u) ∂Latest.rect _ δ) *
       (∫ v in consecutiveMask p δ α η m (fun i=>q i-k.val i) (finalSpin (site k.val) x) y,
          Real.exp (work V (site (fun i=>q i-k.val i)) (finalSpin (site k.val) x) (((m:ℝ)+1)*δ) v)
            ∂Latest.rect _ (((m:ℝ)+1)*δ))) := by
  let R := ((m:ℝ)+1)*δ
  let A (k : Profile n) := frozenBlockMask p δ α η k x (finalSpin (site k) x)
  let B (k : Profile n) := consecutiveMask p δ α η m (fun i=>q i-k i) (finalSpin (site k) x) y
  have he : ((m:ℝ)+2)*δ = δ+R := by dsimp [R]; ring
  rw [he]
  change (∫ w in splitTest δ A B, Real.exp (work V (site q) x (δ+R) w) ∂Latest.rect _ (δ+R)) / profileFactor q = _
  rw [← integral_indicator (splitTest_meas δ (fun k => frozenBlockMask_meas p δ α η k x _)
      (fun k => consecutiveMask_meas p δ α η m _ _ _)),splitTest_indicator δ R V x A B]
  exact full_open_profile_glue q V x hδ (by dsimp [R]; positivity)
    (fun k => frozenBlockMask_meas p δ α η k x _) (fun k => consecutiveMask_meas p δ α η m _ _ _)

#print axioms consecutiveMask_meas
#print axioms consecutive_first_cut
end Paper3.OpenGlue

