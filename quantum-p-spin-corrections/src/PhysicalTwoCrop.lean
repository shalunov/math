module

public import PhysicalVectorJoin
public import PhysicalManyActual
public import ColdAssembly
@[expose] public section

noncomputable section
open MeasureTheory Filter Finset
namespace Paper3.OpenGlue
open Paper3.PhysicalGlue Paper3.Labels
variable {n : ℕ}

theorem split_clock_recovers {q k : Profile n} (a : Allocations q k) (δ : ℝ)
    (w : OpenSlots q → ℝ) :
    w ∘ slotSplit a = clockJoin δ (extractLeft a w) (extractRight a δ w) := by
  funext j
  cases j with
  | inl j => rfl
  | inr j =>
    change w (slotSplit a (.inr j)) = δ+(w (slotSplit a (.inr j))-δ)
    ring

theorem two_open_feature_average {q k : Profile n} (a : Allocations q k) (p : ℕ)
    (x : Spin n) {δ : ℝ} (hδ : 0 < δ) (w : OpenSlots q → ℝ)
    (hu : ∀ j, extractLeft a w j ≤ δ) (hv : ∀ j, 0 ≤ extractRight a δ w j) :
    openFeatureMean p (2*δ) q x w =
      (2:ℝ)⁻¹ • (openFeatureMean p δ k x (extractLeft a w) +
        openFeatureMean p δ (fun i=>q i-k i) (finalSpin (site k) x) (extractRight a δ w)) := by
  let u := extractLeft a w
  let v := extractRight a δ w
  let F : Spin n → EuclideanSpace ℝ (Word n p) := FrozenUpper.physical_feature p
  have hw : vectorWork F (site q) x (2*δ) w =
      vectorWork F (site k) x δ u + vectorWork F (site (fun i=>q i-k i)) (finalSpin (site k) x) δ v := by
    rw [← vector_work_relabel F (slotSplit a)]
    unfold site
    rw [slotSplit_labels,split_clock_recovers,show 2*δ=δ+δ by ring,
      vector_work_join F _ _ x hδ.le hδ.le u v hu hv]
  change (2*δ)⁻¹ • vectorWork F (site q) x (2*δ) w = (2:ℝ)⁻¹ •
    (δ⁻¹ • vectorWork F (site k) x δ u + δ⁻¹ • vectorWork F (site (fun i=>q i-k i)) (finalSpin (site k) x) δ v)
  rw [hw,← smul_add,smul_smul]
  congr 1
  rw [mul_inv]

theorem two_mask_good_crop (p : ℕ) {δ : ℝ} (hδ : 0 < δ) (α η : ℝ) (hη : η ≤ 1)
    (hn : 0<n) (q : Profile n) (x : Spin n) (w : OpenSlots q → ℝ)
    (hm : w ∈ consecutiveMask p δ α η 1 q x x) :
    (activeCount q:ℝ) ≤ (n:ℝ)*(2*α) ∧
      1-‖openFeatureMean p (2*δ) q x w‖^2 ≤ 2*η-η^2 := by
  let z := (patternFeasibleEquiv q).symm (chosenPattern δ w)
  let a := z.2
  let k := z.1.val
  let r : Profile n := fun i => q i-k i
  let y := finalSpin (site k) x
  let u := extractLeft a w
  let v := extractRight a δ w
  change u ∈ frozenBlockMask p δ α η k x y ∧ v ∈ frozenBlockMask p δ α η r y x at hm
  have hk (i : Fin n) : k i+(q i-k i)=q i := Nat.add_sub_of_le (z.1.property i)
  have hkr : k+r=q := funext hk
  have he := active_join_bound k r
  rw [hkr] at he
  have hc : (activeCount q:ℝ) ≤ (activeCount k:ℝ)+(activeCount r:ℝ) := by exact_mod_cast he
  have hs : asPattern a = chosenPattern δ w := (patternFeasibleEquiv q).apply_symm_apply _
  have hu (j : OpenSlots k) : u j ≤ δ := by
    have he := slotSplit_left a j
    rw [hs] at he
    exact (of_decide_eq_true he).le
  have hv (j : OpenSlots r) : 0 ≤ v j := by
    have he := slotSplit_right a j
    rw [hs] at he
    exact sub_nonneg.mpr (not_lt.mp (of_decide_eq_false he))
  have hm1 : (activeCount k:ℝ)≤(n:ℝ)*α ∧
      ‖openFeatureMean p δ k x u-FrozenUpper.physical_feature p x‖ ≤ η ∧
      ‖openFeatureMean p δ k x u-FrozenUpper.physical_feature p y‖ ≤ η := hm.1
  have hm2 : (activeCount r:ℝ)≤(n:ℝ)*α ∧
      ‖openFeatureMean p δ r y v-FrozenUpper.physical_feature p y‖ ≤ η ∧
      ‖openFeatureMean p δ r y v-FrozenUpper.physical_feature p x‖ ≤ η := hm.2
  refine ⟨by linarith [hm1.1,hm2.1],?_⟩
  rw [two_open_feature_average a p x hδ w hu hv]
  exact Paper3.join_defect (FrozenUpper.feature_unit hn p y) hm1.2.2 hm2.2.1 hη

#print axioms two_mask_good_crop
end Paper3.OpenGlue

