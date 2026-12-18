module

public import PhysicalCutWindows
public import MultiMatrix
@[expose] public section

noncomputable section
open MeasureTheory Filter Finset
namespace Paper3.OpenGlue
open Paper3.PhysicalGlue Paper3.Labels
variable {n : ℕ}

def clockWindowFeature (p : ℕ) (δ : ℝ) (q : Profile n) (x : Spin n) (w : OpenSlots q → ℝ)
    (j : ℕ) : EuclideanSpace ℝ (Word n p) :=
  δ⁻¹ • ∫ t in Set.Icc ((j:ℝ)*δ) (((j:ℝ)+1)*δ),
    FrozenUpper.physical_feature p (atTime (site q) x w t)

def cutFeature (p : ℕ) (δ : ℝ) (q : Profile n) (x : Spin n) (w : OpenSlots q → ℝ)
    (j : ℕ) : EuclideanSpace ℝ (Word n p) :=
  FrozenUpper.physical_feature p (atTime (site q) x w ((j:ℝ)*δ))

theorem activeCount_mono {q k : Profile n} (hk : ∀ i, k i ≤ q i) :
    activeCount k ≤ activeCount q := by
  apply card_mono
  intro i hi
  rw [Finset.mem_filter] at hi ⊢
  exact ⟨mem_univ _,lt_of_lt_of_le hi.2 (hk i)⟩

theorem near_endpoint {E : Type*} [NormedAddCommGroup E] {a b z : E} {r d : ℝ}
    (ha : ‖a-z‖≤d) (hb : ‖b-z‖≤r) : ‖a-b‖≤d+r := by
  rw [show a-b=(a-z)+(z-b) by abel]
  exact (norm_add_le _ _).trans (add_le_add ha (by simpa [norm_sub_rev] using hb))

/-- Physical deterministic step after the common-cut Markov estimate. For the same original
    trajectory, geometric tests at all cut endpoints and on every block average imply the
    literal recursive mask, with no independent draw of intermediate spins. -/
theorem window_geometry_implies_mask (p : ℕ) {δ : ℝ} (hδ : 0<δ)
    (α d r : ℝ) (m : ℕ) (q : Profile n) (x : Spin n) (w : OpenSlots q → ℝ)
    (z : EuclideanSpace ℝ (Word n p))
    (hact : (activeCount q:ℝ) ≤ (n:ℝ)*α)
    (hpos : ∀ j, 0<w j) (hupper : ∀ j, w j≤(((m:ℝ)+1)*δ))
    (hno : ∀ j : ℕ, j≤m+1 → ∀ a, w a≠(j:ℝ)*δ)
    (hends : ∀ j : ℕ, j≤m+1 → ‖cutFeature p δ q x w j-z‖≤r)
    (hmean : ∀ j : ℕ, j≤m → ‖clockWindowFeature p δ q x w j-z‖≤d) :
    w ∈ consecutiveMask p δ α (d+r) m q x (finalSpin (site q) x) := by
  induction m generalizing q x w with
  | zero =>
    change w ∈ frozenBlockMask p δ α (d+r) q x (finalSpin (site q) x)
    have hmean0 := hmean 0 le_rfl
    have hm : ‖openFeatureMean p δ q x w-z‖≤d := by
      change ‖(δ⁻¹ • ∫ t in Set.Icc (0:ℝ) δ, FrozenUpper.physical_feature p (atTime (site q) x w t))-z‖≤d
      simpa [clockWindowFeature] using hmean0
    refine ⟨hact,?_,?_⟩
    · apply near_endpoint hm
      have he := hends 0 (by omega)
      simpa [cutFeature,positive_clocks_start x w hpos] using he
    · apply near_endpoint hm
      have he := hends 1 (by omega)
      have hfin : atTime (site q) x w δ = finalSpin (site q) x := by
        apply at_end
        intro j
        simpa using hupper j
      simpa [cutFeature,hfin] using he
  | succ m ih =>
    let a := (patternFeasibleEquiv q).symm (chosenPattern δ w)
    let k := a.1.val
    let l : Profile n := fun i=>q i-k i
    let u := extractLeft a.2 w
    let v := extractRight a.2 δ w
    let y := finalSpin (site k) x
    have hpat : asPattern a.2 = chosenPattern δ w := (patternFeasibleEquiv q).apply_symm_apply _
    have he (j : OpenSlots l) : v j = w (slotSplit a.2 (.inr j))-δ := rfl
    have hv0 : ∀ j, 0<v j := by
      intro j
      have hge := selected_right_clock_ge a.2 δ w hpat j
      have hne : w (slotSplit a.2 (.inr j)) ≠ δ := by
        simpa using hno 1 (by omega) (slotSplit a.2 (.inr j))
      apply lt_of_le_of_ne hge
      intro h
      apply hne
      change 0=v j at h
      rw [he] at h
      linarith
    have hvup : ∀ j, v j≤(((m:ℝ)+1)*δ) := by
      intro j
      have hu := hupper (slotSplit a.2 (.inr j))
      rw [he]
      push_cast at hu
      linarith
    have hvno : ∀ j : ℕ, j≤m+1 → ∀ a', v a'≠(j:ℝ)*δ := by
      intro j hj b hb
      have hn := hno (j+1) (by omega) (slotSplit a.2 (.inr b))
      apply hn
      rw [he] at hb
      push_cast
      linarith
    have hkact : (activeCount k:ℝ) ≤ (n:ℝ)*α :=
      (by exact_mod_cast activeCount_mono a.1.property : (activeCount k:ℝ) ≤ activeCount q).trans hact
    have hlact : (activeCount l:ℝ) ≤ (n:ℝ)*α := by
      have hc : activeCount l≤activeCount q := activeCount_mono (fun i => Nat.sub_le _ _)
      exact (by exact_mod_cast hc : (activeCount l:ℝ) ≤ activeCount q).trans hact
    have hleft_mean : ‖openFeatureMean p δ k x u-z‖≤d := by
      rw [selected_left_mean a.2 p δ x w hpat]
      simpa [clockWindowFeature] using hmean 0 (by omega)
    have hx : ‖FrozenUpper.physical_feature p x-z‖≤r := by
      simpa [cutFeature,positive_clocks_start x w hpos] using hends 0 (by omega)
    have hy0 : atTime (site q) x w δ=y := by
      have hh := selected_right_path a.2 δ x w hpat (t:=0) (by norm_num)
      simpa [y,l,v,positive_clocks_start _ v hv0] using hh
    have hy : ‖FrozenUpper.physical_feature p y-z‖≤r := by
      simpa [cutFeature,hy0] using hends 1 (by omega)
    have ha : u ∈ frozenBlockMask p δ α (d+r) k x y :=
      ⟨hkact,near_endpoint hleft_mean hx,near_endpoint hleft_mean hy⟩
    have hvends (j : ℕ) (hj : j≤m+1) : ‖cutFeature p δ l y v j-z‖≤r := by
      have hh := selected_right_path a.2 δ x w hpat (t:=(j:ℝ)*δ) (by positivity)
      have hs : ((j+1:ℕ):ℝ)*δ = δ+(j:ℝ)*δ := by push_cast; ring
      have hz := hends (j+1) (by omega)
      unfold cutFeature at hz ⊢
      rw [hs,hh] at hz
      exact hz
    have hvmean (j : ℕ) (hj : j≤m) : ‖clockWindowFeature p δ l y v j-z‖≤d := by
      have hh := selected_right_window_mean a.2 p δ x w hpat
        (s:=(j:ℝ)*δ) (t:=((j:ℝ)+1)*δ) (by positivity) (by nlinarith)
      have hs : ((j+1:ℕ):ℝ)*δ = δ+(j:ℝ)*δ := by push_cast; ring
      have ht : (((j+1:ℕ):ℝ)+1)*δ = δ+((j:ℝ)+1)*δ := by push_cast; ring
      unfold clockWindowFeature
      rw [hh]
      have hz := hmean (j+1) (by omega)
      unfold clockWindowFeature at hz
      rw [hs,ht] at hz
      exact hz
    have hright := ih l y v hlact hv0 hvup hvno hvends hvmean
    rw [show finalSpin (site l) y = finalSpin (site q) x from final_split_profile q a.1 x] at hright
    exact ⟨ha,hright⟩

#print axioms window_geometry_implies_mask
end Paper3.OpenGlue

