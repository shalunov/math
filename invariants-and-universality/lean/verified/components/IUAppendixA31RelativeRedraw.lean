import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.Path
import Mathlib.Topology.Piecewise
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Closure
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite relative redraw in a single chart

Scope from the supplied brief for *Invariants and Universality*, Appendix A.3.1.
The source reference is shalunov/math at 6fcbf322f7427c66d562949b1380a8b2cf5c36c9,
invariants-and-universality/Source/cofinite-minor-ideals.tex, lines 23–32.
See also Georgakopoulos, arXiv:2212.05498, Proposition 4.3, p. 8.

The input already prescribes the old spokes. The result concerns only the
finite local redraw, with no conclusion about any iteration of this step.
-/

set_option autoImplicit false

namespace IUAppendixA31RelativeRedraw

universe u v w
variable {V : Type u} {E : Type v}

def Inc (a b : E → V) (e : E) (x : V) : Prop :=
  x = a e ∨ x = b e

def arcSet {X : Type w} [TopologicalSpace X]
    {x y : X} (p : Path x y) : Set X :=
  Set.range (fun z : unitInterval => p z)

structure Drawing (X : Type w) [TopologicalSpace X]
    (a b : E → V) where
  point : V → X
  point_injective : Function.Injective point
  arc : (e : E) → Path (point (a e)) (point (b e))
  embedded : ∀ e : E,
    Topology.IsEmbedding (fun z : unitInterval => arc e z)
  vertex_on : ∀ (e : E) (x : V),
    point x ∈ arcSet (arc e) ↔ Inc a b e x
  meet : ∀ e f : E, e ≠ f →
    arcSet (arc e) ∩ arcSet (arc f) =
      point '' {x : V | Inc a b e x ∧ Inc a b f x}

variable {X : Type w} [TopologicalSpace X]

noncomputable def openDisk
    (c : OpenPartialHomeomorph X (ℝ × ℝ)) (R : ℝ) : Set X :=
  c.symm '' Metric.ball (0 : ℝ × ℝ) R

noncomputable def closedDisk
    (c : OpenPartialHomeomorph X (ℝ × ℝ)) (r : ℝ) : Set X :=
  c.symm '' Metric.closedBall (0 : ℝ × ℝ) r

/-- Use the entire finite drawing to choose the small disk, before moving any points. -/
private theorem smallDisk [Finite V] [Finite E] [T2Space X]
    (a b : E → V) (D : Drawing X a b) (v : V)
    (c : OpenPartialHomeomorph X (ℝ × ℝ)) {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hchart : Metric.closedBall (0 : ℝ × ℝ) R ⊆ c.target)
    (hcenter : c.symm 0 = D.point v) :
    ∃ δ : ℝ, 0 < δ ∧ δ < r ∧
      (∀ x : V, x ≠ v → D.point x ∉ closedDisk c δ) ∧
      (∀ e : E, ¬ Inc a b e v → Disjoint (arcSet (D.arc e)) (closedDisk c δ)) := by
  let A := Set.range (fun x : {x : V // x ≠ v} => D.point x.val)
  let B := ⋃ e : {e : E // ¬ Inc a b e v}, arcSet (D.arc e.val)
  have hA : IsCompact A := (Set.finite_range _).isCompact
  have hB : IsCompact B := isCompact_iUnion fun e => isCompact_range (D.arc e.val).continuous
  have h₀ : c.symm 0 ∈ (A ∪ B)ᶜ := by
    rw [hcenter]
    rintro (⟨x, hx⟩ | he)
    · exact x.property (D.point_injective hx)
    · obtain ⟨e, he⟩ := Set.mem_iUnion.mp he
      exact e.property ((D.vertex_on e.val v).mp he)
  have hz : (0 : ℝ × ℝ) ∈ c.target :=
    hchart (Metric.mem_closedBall_self (hr.trans hrR).le)
  have hc := c.symm.continuousOn.continuousAt (c.open_target.mem_nhds hz)
  obtain ⟨ε, hε, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hc.preimage_mem_nhds ((hA.union hB).isClosed.isOpen_compl.mem_nhds h₀))
  obtain ⟨δ, hd, hlt⟩ := exists_between (lt_min hε hr)
  have hdis : Disjoint (A ∪ B) (closedDisk c δ) := by
    apply Set.disjoint_left.mpr
    rintro _ h ⟨y, hy, rfl⟩
    exact hs (Metric.closedBall_subset_closedBall (hlt.le.trans (min_le_left _ _)) hy) h
  refine ⟨δ, hd, hlt.trans_le (min_le_right _ _), ?_, ?_⟩
  · intro x hx
    exact Set.disjoint_left.mp hdis (Or.inl ⟨⟨x, hx⟩, rfl⟩)
  · intro e he
    exact hdis.mono_left (fun _ h => Or.inr (Set.mem_iUnion.mpr ⟨⟨e, he⟩, h⟩))

section Radial

/- The affine piece sends [a, ρ] to [b, ρ]. Clamping the argument of its
   ratio to [a, ρ] gives the constant factors b/a and 1 on the two remaining
   pieces. In particular there is no division by the norm at 0. -/
private noncomputable def radialLinear (a b ρ t : ℝ) : ℝ :=
  b + (t - a) / (ρ - a) * (ρ - b)

private noncomputable def radialScale (a b ρ t : ℝ) : ℝ :=
  let u := min ρ (max a t)
  radialLinear a b ρ u / u

private noncomputable def radialMap (a b ρ : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  radialScale a b ρ ‖x‖ • x

variable {a b ρ t : ℝ}

private theorem radialScale_inner (haρ : a < ρ) (ht : t ≤ a) :
    radialScale a b ρ t = b / a := by
  simp [radialScale, max_eq_left ht, min_eq_right haρ.le, radialLinear]

private theorem radialScale_outer (ha : 0 < a) (haρ : a < ρ) (ht : ρ ≤ t) :
    radialScale a b ρ t = 1 := by
  have hρ : 0 < ρ := ha.trans haρ
  unfold radialScale
  rw [min_eq_left (ht.trans (le_max_right a t))]
  dsimp only [radialLinear]
  rw [div_self (sub_pos.mpr haρ).ne', one_mul, add_sub_cancel, div_self hρ.ne']

private theorem radialScale_middle (hl : a ≤ t) (hu : t ≤ ρ) :
    radialScale a b ρ t = radialLinear a b ρ t / t := by
  simp only [radialScale, max_eq_right hl, min_eq_right hu]

private theorem radialScale_bound (ha : 0 < a) (hb : 0 < b) (haρ : a < ρ)
    (ht : t ≤ a) : radialScale a b ρ t * t ≤ b := by
  rw [radialScale_inner haρ ht]
  exact (mul_le_mul_of_nonneg_left ht (div_nonneg hb.le ha.le)).trans_eq
    (div_mul_cancel₀ _ ha.ne')

private theorem radialScale_spec (ha : 0 < a) (hb : 0 < b) (haρ : a < ρ) (hbρ : b < ρ)
    (t : ℝ) :
    0 < radialScale a b ρ t ∧
    radialScale b a ρ (radialScale a b ρ t * t) * radialScale a b ρ t = 1 ∧
    (t ≤ ρ → radialScale a b ρ t * t ≤ ρ) := by
  by_cases ht : t ≤ a
  · have h := radialScale_bound ha hb haρ ht
    refine ⟨?_, ?_, fun _ => h.trans hbρ.le⟩
    · rw [radialScale_inner haρ ht]
      exact div_pos hb ha
    · rw [radialScale_inner hbρ h, radialScale_inner haρ ht]
      field_simp
  by_cases hu : ρ ≤ t
  · rw [radialScale_outer ha haρ hu, one_mul, radialScale_outer hb hbρ hu, one_mul]
    exact ⟨zero_lt_one, rfl, id⟩
  have hat : a ≤ t := (lt_of_not_ge ht).le
  have htρ : t ≤ ρ := (lt_of_not_ge hu).le
  have ht0 : 0 < t := ha.trans_le hat
  have h₁ := sub_pos.mpr haρ
  have h₂ := sub_pos.mpr hbρ
  let y := radialLinear a b ρ t
  have hby : b ≤ y :=
    le_add_of_nonneg_right (mul_nonneg
      (div_nonneg (sub_nonneg.mpr hat) h₁.le) h₂.le)
  have hyρ : y ≤ ρ := by
    have hs : (t - a) / (ρ - a) ≤ 1 := (div_le_one h₁).mpr (sub_le_sub_right htρ a)
    change b + _ ≤ ρ
    rw [← le_sub_iff_add_le']
    exact mul_le_of_le_one_left h₂.le hs
  have hy : 0 < y := hb.trans_le hby
  have hinv : radialLinear b a ρ y = t := by
    dsimp only [y, radialLinear]
    rw [add_sub_cancel_left, mul_div_cancel_right₀ _ h₂.ne', div_mul_cancel₀ _ h₁.ne',
      add_sub_cancel]
  rw [radialScale_middle hat htρ, div_mul_cancel₀ _ ht0.ne', radialScale_middle hby hyρ, hinv]
  refine ⟨div_pos hy ht0, ?_, fun _ => hyρ⟩
  change t / y * (y / t) = 1
  field_simp

private theorem radialScale_continuous (ha : 0 < a) (haρ : a < ρ) (b : ℝ) :
    Continuous (radialScale a b ρ) := by
  have hu : Continuous (fun t : ℝ => min ρ (max a t)) :=
    continuous_const.min (continuous_const.max continuous_id)
  have hne : ∀ t : ℝ, min ρ (max a t) ≠ 0 :=
    fun t => (lt_min (ha.trans haρ) (ha.trans_le (le_max_left _ _))).ne'
  exact (continuous_const.add (((hu.sub continuous_const).div_const _).mul
    continuous_const)).div hu hne

/-- The new radius is continuous and affine on each of the three pieces.
The formulas agree at both joins and give the values 0, b, ρ at 0, a, ρ. -/
private theorem radialProfile (ha : 0 < a) (haρ : a < ρ) (b : ℝ) :
    let f := fun t : ℝ => radialScale a b ρ t * t
    Continuous f ∧ (∀ t ≤ a, f t = b / a * t) ∧
      (∀ t ∈ Set.Icc a ρ, f t = radialLinear a b ρ t) ∧
      (∀ t ≥ ρ, f t = t) ∧ f 0 = 0 ∧ f a = b ∧ f ρ = ρ := by
  dsimp only
  refine ⟨(radialScale_continuous ha haρ b).mul continuous_id, ?_, ?_, ?_, mul_zero _, ?_, ?_⟩
  · intro t ht
    rw [radialScale_inner haρ ht]
  · intro t ht
    rw [radialScale_middle ht.1 ht.2, div_mul_cancel₀ _ (ha.trans_le ht.1).ne']
  · intro t ht
    rw [radialScale_outer ha haρ ht, one_mul]
  · rw [radialScale_inner haρ le_rfl, div_mul_cancel₀ _ ha.ne']
  · rw [radialScale_outer ha haρ le_rfl, one_mul]

private theorem radialMap_continuous (ha : 0 < a) (haρ : a < ρ) (b : ℝ) :
    Continuous (radialMap a b ρ) :=
  ((radialScale_continuous ha haρ b).comp continuous_norm).smul continuous_id

private theorem radialMap_norm (ha : 0 < a) (hb : 0 < b) (haρ : a < ρ) (hbρ : b < ρ)
    (x : ℝ × ℝ) : ‖radialMap a b ρ x‖ = radialScale a b ρ ‖x‖ * ‖x‖ := by
  rw [radialMap, norm_smul, Real.norm_of_nonneg (radialScale_spec ha hb haρ hbρ ‖x‖).1.le]

private theorem radialMap_inverse (ha : 0 < a) (hb : 0 < b) (haρ : a < ρ) (hbρ : b < ρ) :
    Function.LeftInverse (radialMap b a ρ) (radialMap a b ρ) := by
  intro x
  change radialScale b a ρ ‖radialMap a b ρ x‖ • radialMap a b ρ x = x
  rw [radialMap_norm ha hb haρ hbρ, radialMap, smul_smul,
    (radialScale_spec ha hb haρ hbρ ‖x‖).2.1, one_smul]

private theorem radialMap_ball (ha : 0 < a) (hb : 0 < b) (haρ : a < ρ) (hbρ : b < ρ) :
    Set.MapsTo (radialMap a b ρ) (Metric.closedBall 0 a) (Metric.closedBall 0 b) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
  rw [radialMap_norm ha hb haρ hbρ]
  exact radialScale_bound ha hb haρ hx

private theorem radialMap_spoke {R : ℝ} (ha : 0 < a) (hb : 0 < b) (haρ : a < ρ)
    (hbρ : b < ρ) (hρR : ρ < R) (d : ℝ × ℝ) (hd : ‖d‖ = 1) :
    Set.MapsTo (radialMap a b ρ) ((fun s : ℝ => s • d) '' Set.Ico 0 R)
      ((fun s : ℝ => s • d) '' Set.Ico 0 R) := by
  rintro _ ⟨s, hs, rfl⟩
  have hp := radialScale_spec ha hb haρ hbρ s
  refine ⟨radialScale a b ρ s * s, ⟨mul_nonneg hp.1.le hs.1, ?_⟩, ?_⟩
  · rcases le_total s ρ with h | h
    · exact (hp.2.2 h).trans_lt hρR
    · obtain ⟨_, _, _, houter, _⟩ := radialProfile ha haρ b
      exact (houter s h).trans_lt hs.2
  · dsimp only [radialMap]
    rw [norm_smul, Real.norm_of_nonneg hs.1, hd, mul_one, smul_smul]

private theorem planeRedraw {δ r ρ R : ℝ} (hd : 0 < δ) (hdr : δ < r) (hrρ : r < ρ)
    (hρR : ρ < R) :
    ∃ F : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), F 0 = 0 ∧ (∀ x, ρ ≤ ‖x‖ → F x = x) ∧
      (F '' Metric.closedBall (0 : ℝ × ℝ) δ = Metric.closedBall (0 : ℝ × ℝ) r) ∧
      (∀ d : ℝ × ℝ, ‖d‖ = 1 → F '' ((fun s : ℝ => s • d) '' Set.Ico 0 R) =
        ((fun s : ℝ => s • d) '' Set.Ico 0 R)) := by
  have hr := hd.trans hdr
  have hdρ := hdr.trans hrρ
  let F : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
    { toFun := radialMap δ r ρ
      invFun := radialMap r δ ρ
      left_inv := radialMap_inverse hd hr hdρ hrρ
      right_inv := radialMap_inverse hr hd hrρ hdρ
      continuous_toFun := radialMap_continuous hd hdρ r
      continuous_invFun := radialMap_continuous hr hrρ δ }
  have himage {s t : Set (ℝ × ℝ)} (hf : Set.MapsTo (radialMap δ r ρ) s t)
      (hg : Set.MapsTo (radialMap r δ ρ) t s) : F '' s = t := by
    refine Set.Subset.antisymm hf.image_subset ?_
    exact fun y hy => ⟨F.symm y, hg hy, F.apply_symm_apply y⟩
  refine ⟨F, ?_, ?_, himage (radialMap_ball hd hr hdρ hrρ) (radialMap_ball hr hd hrρ hdρ), ?_⟩
  · exact smul_zero (radialScale δ r ρ ‖(0 : ℝ × ℝ)‖)
  · intro x hx
    change radialScale δ r ρ ‖x‖ • x = x
    rw [radialScale_outer hd hdρ hx, one_smul]
  · intro d h
    exact himage (radialMap_spoke hd hr hdρ hrρ hρR d h) (radialMap_spoke hr hd hrρ hdρ hρR d h)

end Radial

/-- Conjugate on the chart and extend by the identity. The compact disk of radius
`ρ` leaves an open neighborhood of every point outside the chart fixed. -/
private theorem chartRedraw [T2Space X]
    (c : OpenPartialHomeomorph X (ℝ × ℝ)) {ρ R : ℝ} (hρR : ρ < R)
    (hchart : Metric.closedBall (0 : ℝ × ℝ) R ⊆ c.target)
    (F : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (hF : ∀ x, ρ ≤ ‖x‖ → F x = x) :
    ∃ H : X ≃ₜ X, closure {x : X | H x ≠ x} ⊆ openDisk c R ∧
      ∀ y ∈ Metric.closedBall (0 : ℝ × ℝ) R, H (c.symm y) = c.symm (F y) := by
  classical
  have hρ : Metric.closedBall (0 : ℝ × ℝ) ρ ⊆ c.target :=
    (Metric.closedBall_subset_closedBall hρR.le).trans hchart
  let K := closedDisk c ρ
  have hK : IsClosed K :=
    ((isCompact_closedBall (0 : ℝ × ℝ) ρ).image_of_continuousOn
      (c.symm.continuousOn.mono hρ)).isClosed
  let lift (G : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (x : X) :=
    if x ∈ c.source then c.symm (G (c x)) else x
  have liftOn (G : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (x : X) (hx : x ∈ c.source) :
      lift G x = c.symm (G (c x)) := ite_eq_left hx
  have maps (G : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (hg : ∀ y, ρ ≤ ‖y‖ → G y = y) :
      Set.MapsTo G c.target c.target := by
    intro y hy
    by_cases he : G y = y
    · rwa [he]
    apply hρ
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_of_not_gt fun hz => he (G.injective (hg (G y) hz.le))
  have liftOff (G : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (hg : ∀ y, ρ ≤ ‖y‖ → G y = y)
      (x : X) (hx : x ∉ K) : lift G x = x := by
    by_cases hs : x ∈ c.source
    · have ht : ρ ≤ ‖c x‖ := by
        apply le_of_not_gt
        intro ht
        apply hx
        refine ⟨c x, ?_, c.left_inv hs⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        exact ht.le
      rw [liftOn G x hs, hg (c x) ht, c.left_inv hs]
    · exact ite_eq_right hs
  have liftCont (G : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (hg : ∀ y, ρ ≤ ‖y‖ → G y = y) :
      Continuous (lift G) := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ c.source
    · have hc : ContinuousOn (lift G) c.source := by
        refine (c.symm.continuousOn.comp
          (G.continuous.comp_continuousOn c.continuousOn) ?_).congr (liftOn G)
        exact fun _ hz => maps G hg (c.map_source hz)
      exact hc.continuousAt (c.open_source.mem_nhds hx)
    · have hcx : x ∉ K := by
        rintro ⟨y, hy, rfl⟩
        exact hx (c.map_target (hρ hy))
      have hc : ContinuousOn (lift G) Kᶜ :=
        continuousOn_id.congr (fun z hz => liftOff G hg z hz)
      exact hc.continuousAt (hK.isOpen_compl.mem_nhds hcx)
  have liftInv (G : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (hg : ∀ y, ρ ≤ ‖y‖ → G y = y) :
      Function.LeftInverse (lift G.symm) (lift G) := by
    intro x
    by_cases hx : x ∈ c.source
    · have ht := maps G hg (c.map_source hx)
      rw [liftOn G x hx, liftOn G.symm _ (c.map_target ht), c.right_inv ht,
        G.symm_apply_apply, c.left_inv hx]
    · simp only [lift, ite_eq_right hx]
  have hFi : ∀ y, ρ ≤ ‖y‖ → F.symm y = y := by
    intro y hy
    exact F.injective ((F.apply_symm_apply y).trans (hF y hy).symm)
  let H : X ≃ₜ X :=
    { toFun := lift F
      invFun := lift F.symm
      left_inv := liftInv F hF
      right_inv := liftInv F.symm hFi
      continuous_toFun := liftCont F hF
      continuous_invFun := liftCont F.symm hFi }
  refine ⟨H, ?_, ?_⟩
  · have hs : {x : X | H x ≠ x} ⊆ K := by
      intro x hx
      by_contra hk
      exact hx (liftOff F hF x hk)
    exact (closure_minimal hs hK).trans (Set.image_mono (Metric.closedBall_subset_ball hρR))
  · intro y hy
    change lift F (c.symm y) = _
    rw [liftOn F _ (c.map_target (hchart hy)), c.right_inv (hchart hy)]

/-- Transport a set of chart coordinates contained in the chart's closed ball. -/
private theorem transportImage
    (c : OpenPartialHomeomorph X (ℝ × ℝ)) {R : ℝ}
    (F : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (H : X ≃ₜ X)
    (hc : ∀ y ∈ Metric.closedBall (0 : ℝ × ℝ) R, H (c.symm y) = c.symm (F y))
    (S : Set (ℝ × ℝ)) (hS : S ⊆ Metric.closedBall (0 : ℝ × ℝ) R) :
    H '' (c.symm '' S) = c.symm '' (F '' S) := by
  rw [Set.image_image, Set.image_image]
  exact Set.image_congr (fun y hy => hc y (hS hy))

/-- In the disk an old incident trace is a whole spoke. Outside, every point
of the trace is fixed. This gives setwise invariance without reparametrizing it. -/
private theorem oldTraces
    (a b : E → V) (D : Drawing X a b) (E₀ : Set E) (v : V)
    (c : OpenPartialHomeomorph X (ℝ × ℝ)) {R : ℝ}
    (holdE : ∀ e ∈ E₀, ¬ Inc a b e v →
      Disjoint (arcSet (D.arc e)) (openDisk c R))
    (hspoke : ∀ e ∈ E₀, Inc a b e v →
      ∃ d : ℝ × ℝ, ‖d‖ = 1 ∧
        arcSet (D.arc e) ∩ openDisk c R =
          (fun s : ℝ => c.symm (s • d)) '' Set.Ico 0 R)
    (F : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (H : X ≃ₜ X)
    (hc : ∀ y ∈ Metric.closedBall (0 : ℝ × ℝ) R, H (c.symm y) = c.symm (F y))
    (hout : ∀ x ∉ openDisk c R, H x = x)
    (hdir : ∀ d : ℝ × ℝ, ‖d‖ = 1 →
      F '' ((fun s : ℝ => s • d) '' Set.Ico 0 R) = ((fun s : ℝ => s • d) '' Set.Ico 0 R)) :
    ∀ e ∈ E₀, H '' arcSet (D.arc e) = arcSet (D.arc e) := by
  intro e he
  by_cases hi : Inc a b e v
  · obtain ⟨d, hd, htr⟩ := hspoke e he hi
    let S := (fun s : ℝ => s • d) '' Set.Ico 0 R
    have hS : S ⊆ Metric.closedBall (0 : ℝ × ℝ) R := by
      rintro _ ⟨s, hs, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, hd, mul_one,
        Real.norm_of_nonneg hs.1]
      exact hs.2.le
    have hinside : H '' (arcSet (D.arc e) ∩ openDisk c R) =
        arcSet (D.arc e) ∩ openDisk c R := by
      rw [htr]
      have him := transportImage c F H hc S hS
      rw [show F '' S = S from hdir d hd] at him
      simpa only [S, Set.image_image] using him
    have hrest : Set.EqOn H id (arcSet (D.arc e) \ openDisk c R) :=
      fun x hx => hout x hx.2
    conv_lhs => rw [← Set.inter_union_sdiff (arcSet (D.arc e)) (openDisk c R)]
    rw [Set.image_union, hinside, hrest.image_eq_self, Set.inter_union_sdiff]
  · exact Set.EqOn.image_eq_self (fun x hx => hout x
      (Set.disjoint_left.mp (holdE e he hi) hx))

/-- Fixing either endpoint forces an interval homeomorphism to be increasing. -/
private theorem fixedIntervalEnds (g : unitInterval ≃ₜ unitInterval)
    (hg : g 0 = 0 ∨ g 1 = 1) : g 0 = 0 ∧ g 1 = 1 := by
  have hle : g ⊥ ≤ g ⊤ := by
    change g 0 ≤ g 1
    rcases hg with h | h
    · rw [h]
      exact unitInterval.nonneg'
    · rw [h]
      exact unitInterval.le_one'
  have hm := (g.continuous.strictMono_of_inj_boundedOrder hle g.injective).monotone
  obtain ⟨s, hs⟩ := g.surjective 0
  obtain ⟨t, ht⟩ := g.surjective 1
  exact ⟨le_antisymm ((hm (unitInterval.nonneg' (t := s))).trans hs.le) unitInterval.nonneg',
    le_antisymm unitInterval.le_one' (ht.ge.trans (hm (unitInterval.le_one' (t := t))))⟩

/-- Conjugate the restriction of the ambient map by the parametrization onto its range. -/
private theorem fixedArcEnds {x y : X} (p : Path x y)
    (hp : Topology.IsEmbedding (fun z : unitInterval => p z)) (H : X ≃ₜ X)
    (htrace : H '' arcSet p = arcSet p) (hfix : H x = x ∨ H y = y) :
    H x = x ∧ H y = y := by
  let j : unitInterval ≃ₜ arcSet p := hp.toHomeomorph
  let k : arcSet p ≃ₜ arcSet p := (H.image (arcSet p)).trans (Homeomorph.setCongr htrace)
  let g := (j.trans k).trans j.symm
  have fixed (z : unitInterval) : g z = z ↔ H (p z) = p z := by
    have heq : p (g z) = H (p z) :=
      congrArg Subtype.val (j.apply_symm_apply (k (j z)))
    rw [← heq]
    exact hp.injective.eq_iff.symm
  have h₀ : g 0 = 0 ↔ H x = x := by simpa only [p.source] using fixed 0
  have h₁ : g 1 = 1 ↔ H y = y := by simpa only [p.target] using fixed 1
  exact (fixedIntervalEnds g (hfix.imp h₀.mpr h₁.mpr)).imp h₀.mp h₁.mp

/-- The old paths retain their parameters. Only the other paths are composed with H. -/
private theorem redrawDrawing (a b : E → V) (D : Drawing X a b) (E₀ : Set E)
    (H : X ≃ₜ X)
    (htrace : ∀ e ∈ E₀, H '' arcSet (D.arc e) = arcSet (D.arc e))
    (hfix : ∀ e ∈ E₀, H (D.point (a e)) = D.point (a e) ∨
      H (D.point (b e)) = D.point (b e)) :
    ∃ D' : Drawing X a b, D'.point = H ∘ D.point ∧
      (∀ e : E, arcSet (D'.arc e) = H '' arcSet (D.arc e)) ∧
      (∀ e ∈ E₀, ∀ z : unitInterval, D'.arc e z = D.arc e z) ∧
      (∀ e : E, e ∉ E₀ → ∀ z : unitInterval, D'.arc e z = H (D.arc e z)) := by
  classical
  have ends (e : E) (he : e ∈ E₀) :=
    fixedArcEnds (D.arc e) (D.embedded e) H (htrace e he) (hfix e he)
  let P (e : E) : Path (H (D.point (a e))) (H (D.point (b e))) :=
    if he : e ∈ E₀ then (D.arc e).cast (ends e he).1 (ends e he).2
    else (D.arc e).map H.continuous
  have imageP (e : E) : arcSet (P e) = H '' arcSet (D.arc e) := by
    unfold P
    split
    next he => exact (htrace e he).symm
    · exact Set.range_comp H (D.arc e)
  refine ⟨{ point := H ∘ D.point
            point_injective := H.injective.comp D.point_injective
            arc := P
            embedded := ?_
            vertex_on := ?_
            meet := ?_ }, rfl, imageP, ?_, ?_⟩
  · intro e
    unfold P
    split
    · exact D.embedded e
    · exact H.isEmbedding.comp (D.embedded e)
  · intro e x
    rw [imageP]
    exact H.injective.mem_set_image.trans (D.vertex_on e x)
  · intro e f hef
    rw [imageP, imageP, ← Set.image_inter H.injective, D.meet e f hef]
    exact (Set.image_comp H D.point _).symm
  · intro e he z
    change P e z = _
    unfold P
    rw [dite_eq_left he]
    rfl
  · intro e he z
    change P e z = _
    unfold P
    rw [dite_eq_right he]
    rfl

/-- Finite relative redraw for a single chart with prescribed old spokes.
This is the local step only, with independent sets of old vertices and edges. -/
theorem relativeRedraw
    [Finite V] [Finite E] [T2Space X]
    (a b : E → V) (D : Drawing X a b)
    (V₀ : Set V) (E₀ : Set E) (v : V)
    (hv : v ∈ V₀)
    (c : OpenPartialHomeomorph X (ℝ × ℝ))
    (r R : ℝ) (hr : 0 < r) (hrR : r < R)
    (hchart : Metric.closedBall (0 : ℝ × ℝ) R ⊆ c.target)
    (hcenter : c.symm 0 = D.point v)
    (holdV : ∀ x ∈ V₀, x ≠ v →
      D.point x ∉ openDisk c R)
    (holdE : ∀ e ∈ E₀, ¬ Inc a b e v →
      Disjoint (arcSet (D.arc e)) (openDisk c R))
    (hspoke : ∀ e ∈ E₀, Inc a b e v →
      ∃ d : ℝ × ℝ, ‖d‖ = 1 ∧
        arcSet (D.arc e) ∩ openDisk c R =
          (fun s : ℝ => c.symm (s • d)) '' Set.Ico 0 R) :
    ∃ (H : X ≃ₜ X) (D' : Drawing X a b),
      closure {x : X | H x ≠ x} ⊆ openDisk c R ∧
      H (D.point v) = D.point v ∧
      D'.point = H ∘ D.point ∧
      (∀ e : E,
        arcSet (D'.arc e) = H '' arcSet (D.arc e)) ∧
      (∀ x ∈ V₀, D'.point x = D.point x) ∧
      (∀ e ∈ E₀, ∀ z : unitInterval,
        D'.arc e z = D.arc e z) ∧
      (∀ e : E, e ∉ E₀ → ∀ z : unitInterval,
        D'.arc e z = H (D.arc e z)) ∧
      (∀ x : V, x ≠ v →
        D'.point x ∉ closedDisk c r) ∧
      (∀ e : E, ¬ Inc a b e v →
        Disjoint (arcSet (D'.arc e)) (closedDisk c r)) := by
  obtain ⟨δ, hd, hdr, hvertices, hedges⟩ := smallDisk a b D v c hr hrR hchart hcenter
  obtain ⟨ρ, hrρ, hρR⟩ := exists_between hrR
  obtain ⟨F, hzero, houter, hball, hdir⟩ := planeRedraw hd hdr hrρ hρR
  obtain ⟨H, hsupp, hc⟩ := chartRedraw c hρR hchart F houter
  have hdisk : H '' closedDisk c δ = closedDisk c r := by
    unfold closedDisk
    rw [transportImage c F H hc _ (Metric.closedBall_subset_closedBall (hdr.trans hrR).le),
      hball]
  have hout : ∀ x ∉ openDisk c R, H x = x := by
    intro x hx
    by_contra h
    exact hx (hsupp (subset_closure h))
  have hfixed : ∀ x ∈ V₀, H (D.point x) = D.point x := by
    intro x hx
    by_cases h : x = v
    · rw [h, ← hcenter, hc _ (Metric.mem_closedBall_self (hr.trans hrR).le), hzero]
    · exact hout _ (holdV x hx h)
  have htrace := oldTraces a b D E₀ v c holdE hspoke F H hc hout hdir
  -- For an incident old edge the center provides the fixed end, independently of V₀
  -- membership of the other endpoint. The interval argument supplies that other end.
  have hfix : ∀ e ∈ E₀, H (D.point (a e)) = D.point (a e) ∨
      H (D.point (b e)) = D.point (b e) := by
    intro e he
    by_cases hi : Inc a b e v
    · rcases hi with h | h
      · exact Or.inl (h ▸ hfixed v hv)
      · exact Or.inr (h ▸ hfixed v hv)
    · exact Or.inl (hout _ (Set.disjoint_left.mp (holdE e he hi)
        ((D.vertex_on e (a e)).mpr (Or.inl rfl))))
  obtain ⟨D', hp, him, hkeep, hnew⟩ := redrawDrawing a b D E₀ H htrace hfix
  refine ⟨H, D', hsupp, hfixed v hv, hp, him, ?_, hkeep, hnew, ?_, ?_⟩
  · intro x hx
    rw [hp]
    exact hfixed x hx
  · intro x hx
    rw [hp, Function.comp_apply, ← hdisk, H.injective.mem_set_image]
    exact hvertices x hx
  · intro e he
    rw [him, ← hdisk]
    exact Set.disjoint_image_of_injective H.injective (hedges e he)

end IUAppendixA31RelativeRedraw
