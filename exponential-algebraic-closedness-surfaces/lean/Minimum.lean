module
public import Reduction
public import Mathlib.Analysis.Complex.AbsMax
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI
variable {n : ℕ} {V : Set (Point n)}

/-- An analytic disc as a germ. The target may be singular. -/
def Disc (γ : ℂ → Point n) := ∀ᶠ z in 𝓝 (0 : ℂ), DifferentiableAt ℂ γ z

theorem disc_coord {γ : ℂ → Point n} (h : Disc γ) (j : Coord n) :
    ∀ᶠ z in 𝓝 (0 : ℂ), DifferentiableAt ℂ (fun z => coords (γ z) j) z := by
  filter_upwards [h] with z hz
  cases j with
  | inl i => exact (differentiableAt_apply _ _).comp z hz.fst
  | inr i => exact (differentiableAt_apply _ _).comp z hz.snd

theorem coord_cont (i : Coord n) : Continuous (fun p : Point n => coords p i) := by
  cases i with
  | inl i => exact (continuous_apply i).comp continuous_fst
  | inr i => exact (continuous_apply i).comp continuous_snd

/-- A compact set has a point through which it contains no nonconstant
analytic disc. Successive coordinate maxima avoid smoothness assumptions. -/
theorem compact_peak (M : Set (Point n)) (hk : IsCompact M) (hne : M.Nonempty) :
    ∃ p ∈ M, ∀ γ : ℂ → Point n, Disc γ → γ 0 = p → (∀ᶠ z in 𝓝 (0 : ℂ), γ z ∈ M) →
      ∀ᶠ z in 𝓝 (0 : ℂ), γ z = p := by
  classical
  have peak : ∀ s : Finset (Coord n), ∃ K ⊆ M, IsCompact K ∧ K.Nonempty ∧
      ∀ γ : ℂ → Point n, Disc γ → γ 0 ∈ K → (∀ᶠ z in 𝓝 (0 : ℂ), γ z ∈ M) →
        ∀ᶠ z in 𝓝 (0 : ℂ), γ z ∈ K ∧ ∀ i ∈ s, coords (γ z) i = coords (γ 0) i := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨M,Subset.rfl,hk,hne,fun _ _ _ h => h.mono (fun _ hz => ⟨hz,by simp⟩)⟩
    | @insert j s _ ih =>
      obtain ⟨K,hs,hK,he,hd⟩ := ih
      obtain ⟨v,hv,hm⟩ := hK.exists_isMaxOn he (coord_cont j).norm.continuousOn
      refine ⟨K ∩ {p | ‖coords p j‖ = ‖coords v j‖},inter_subset_left.trans hs,
        hK.inter_right (isClosed_eq (coord_cont j).norm continuous_const),⟨v,hv,rfl⟩,?_⟩
      intro γ hγ h0 hh
      have hprev := hd γ hγ h0.1 hh
      have heq : ‖coords (γ 0) j‖ = ‖coords v j‖ := h0.2
      have mx : IsLocalMax (norm ∘ (fun z => coords (γ z) j)) (0 : ℂ) := by
        filter_upwards [hprev] with z hz
        change ‖coords (γ z) j‖ ≤ ‖coords (γ 0) j‖
        rw [heq]
        exact hm hz.1
      have hfix := Complex.eventually_eq_of_isLocalMax_norm (disc_coord hγ j) mx
      filter_upwards [hprev,hfix] with z hz hconst
      refine ⟨⟨hz.1,(congrArg norm hconst).trans heq⟩,fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | h
      · exact hconst
      · exact hz.2 i h
  obtain ⟨K,hs,_,⟨p,hp⟩,h⟩ := peak Finset.univ
  refine ⟨p,hs hp,fun γ hγ he hmem => ?_⟩
  filter_upwards [h γ hγ (he.symm ▸ hp) hmem] with z hz
  rw [← he]
  exact Prod.ext (funext fun i => hz.2 (.inl i) (Finset.mem_univ _))
    (funext fun i => hz.2 (.inr i) (Finset.mem_univ _))

/-- Local analytic geometry needed by the alternative. The inverse
image of a line through D(p) is cut by at most n-1 holomorphic germs. -/
def LineDisc (V : Set (Point n)) (D : Point n → Vec n) (p : Point n) :=
  ∃ (γ : ℂ → Point n) (u : ℂ → ℂ), Disc γ ∧ γ 0 = p ∧
    (∃ᶠ z in 𝓝 (0 : ℂ), γ z ≠ p) ∧
    (∀ᶠ z in 𝓝 (0 : ℂ), DifferentiableAt ℂ u z) ∧ u 0 = 1 ∧
    ∀ᶠ z in 𝓝 (0 : ℂ), γ z ∈ V ∧ D (γ z) = u z • D p

def LocalSection :=
  ∀ (n : ℕ), 0 < n → ∀ V : Set (Point n), ClosedG V → Irred V → Fold V →
    ∀ p ∈ V, ∀ D : Point n → Vec n,
      (∀ᶠ y in 𝓝 p, DifferentiableAt ℂ D y) → D p ≠ 0 → LineDisc V D p

/-- Quantitative separation of one interior test value from the
boundary of a compact piece. No zero or derivative lower bound. -/
structure Region (V : Set (Point n)) (K : Set (Point n)) (D : Point n → Vec n)
    (v : Point n) : Prop where
  compact : IsCompact K
  sub : K ⊆ V
  test : v ∈ K
  continuous : ContinuousOn D K
  inside : ∀ p ∈ K, ‖D p‖ ≤ ‖D v‖ → K ∈ 𝓝[V] p
  hol : ∀ p ∈ K, ‖D p‖ ≤ ‖D v‖ → ∀ᶠ y in 𝓝 p, DifferentiableAt ℂ D y

theorem minimum_alternative {K : Set (Point n)} {D : Point n → Vec n} {v : Point n}
    (h : Region V K D v) :
    (∃ p ∈ K, D p = 0) ∨
    ∃ p ∈ K, ‖D p‖ ≤ ‖D v‖ ∧ D p ≠ 0 ∧ ¬ LineDisc V D p := by
  obtain ⟨w,hw,hm⟩ := h.compact.exists_isMinOn ⟨v,h.test⟩ h.continuous.norm
  let M := {p ∈ K | ‖D p‖ = ‖D w‖}
  have hk : IsCompact M :=
    h.compact.of_isClosed_subset (h.continuous.norm.preimage_isClosed_of_isClosed h.compact.isClosed (isClosed_singleton (x := ‖D w‖))) (fun _ h => h.1)
  obtain ⟨p,⟨hp,he⟩,hpeak⟩ := compact_peak M hk ⟨w,hw,rfl⟩
  have hle : ‖D p‖ ≤ ‖D v‖ := he.le.trans (hm h.test)
  by_cases hd : D p = 0
  · exact Or.inl ⟨p,hp,hd⟩
  refine Or.inr ⟨p,hp,hle,hd,?_⟩
  rintro ⟨γ,u,hγ,h0,hne,hu,hu0,hz⟩
  have hcont : Tendsto γ (𝓝 (0 : ℂ)) (𝓝 p) := by
    rw [← h0]
    exact hγ.self_of_nhds.continuousAt
  have hK := (tendsto_nhdsWithin_iff.mpr ⟨hcont,hz.mono (fun _ hy => hy.1)⟩)
    (h.inside p hp hle)
  have hu_min : IsLocalMin (norm ∘ u) 0 := by
    filter_upwards [hK,hz] with z hk' hz'
    have hl : ‖D p‖ ≤ ‖D (γ z)‖ := he.le.trans (hm hk')
    rw [hz'.2,norm_smul] at hl
    change ‖u 0‖ ≤ ‖u z‖
    rw [hu0,norm_one]
    exact le_of_mul_le_mul_right (by rw [one_mul]; exact hl) (norm_pos_iff.mpr hd)
  have hconst := (Complex.eventually_eq_or_eq_zero_of_isLocalMin_norm hu hu_min).resolve_right
    (hu0.symm ▸ one_ne_zero)
  apply hne
  refine (hpeak γ hγ h0 ?_).mono (fun _ H => not_not.mpr H)
  filter_upwards [hK,hz,hconst] with z hk' hz' hu'
  exact ⟨hk',by rw [hz'.2,hu',hu0,one_smul,he]⟩
end EAC.ResultI
end
