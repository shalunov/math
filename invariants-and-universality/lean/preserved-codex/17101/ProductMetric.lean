import HostCategory

/-!
The exact product metric in §17.10.2. The head of length zero is zero, so its
candidate distance is the diameter bound. A head of length n+1 includes coordinate n.
-/

namespace IU17101

open Filter Topology InvariantsUniversality.LCLower

namespace ProductMetric

/-- The maximum of the first n coordinates, including zero as a lower bound. -/
noncomputable def head (v : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => max (head v n) (v n)

theorem head_nonneg (v : ℕ → ℝ) (n : ℕ) : 0 ≤ head v n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact ih.trans (le_max_left _ _)

theorem head_le (v : ℕ → ℝ) (n : ℕ) {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ i < n, v i ≤ d) : head v n ≤ d := by
  induction n with
  | zero => exact hd
  | succ n ih =>
    exact max_le (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h n n.lt_succ_self)

theorem le_head (v : ℕ → ℝ) {i n : ℕ} (hi : i < n) : v i ≤ head v n := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ hi)
  | succ n ih =>
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with h | rfl
    · exact (ih h).trans (le_max_left _ _)
    · exact le_max_right _ _

/-- The discounted distance as a function of the sequence of coordinate distances. -/
noncomputable def cost (e v : ℕ → ℝ) : ℝ := ⨅ n, head v n + e n

variable {e : ℕ → ℝ}

theorem cost_le (ep : ∀ n, 0 < e n) (v : ℕ → ℝ) (n : ℕ) :
    cost e v ≤ head v n + e n :=
  ciInf_le ⟨0, Set.forall_mem_range.mpr fun i => add_nonneg (head_nonneg _ i) (ep i).le⟩ n

theorem cost_eq (ep : ∀ n, 0 < e n) (e0 : e 0 = 1) (elim : Tendsto e atTop (𝓝 0))
    (v : ℕ → ℝ) (d : ℝ) (hd : 0 ≤ d) (h1 : d ≤ 1)
    (hu : ∀ i, v i ≤ d) (hl : ∀ i, d ≤ v i + e (i + 1)) : cost e v = d := by
  apply le_antisymm
  · have h := ge_of_tendsto (elim.const_add d) (Eventually.of_forall fun n =>
      (cost_le ep v n).trans (add_le_add_left (head_le v n hd (fun i _ => hu i)) _))
    simpa only [add_zero] using h
  · apply le_ciInf
    intro n
    cases n with
    | zero => simpa [head, e0] using h1
    | succ n => exact (hl n).trans (add_le_add_left (le_head v n.lt_succ_self) _)

theorem cost_triangle (ep : ∀ n, 0 < e n) (u v w : ℕ → ℝ)
    (h : ∀ i, u i ≤ v i + w i) : cost e u ≤ cost e v + cost e w := by
  apply le_ciInf_add_ciInf
  intro n m
  rw [add_add_add_comm]
  apply (cost_le ep u (min n m)).trans
  apply add_le_add
  · refine head_le _ _ (add_nonneg (head_nonneg _ n) (head_nonneg _ m)) ?_
    intro i hi
    exact (h i).trans (add_le_add (le_head _ (lt_of_lt_of_le hi (min_le_left _ _)))
      (le_head _ (lt_of_lt_of_le hi (min_le_right _ _))))
  · rcases le_total n m with hnm | hmn
    · rw [min_eq_left hnm]
      exact le_add_of_nonneg_right (ep m).le
    · rw [min_eq_right hmn]
      exact le_add_of_nonneg_left (ep n).le

theorem cost_pos (ep : ∀ n, 0 < e n) (em : Antitone e) (v : ℕ → ℝ)
    (i : ℕ) (hi : 0 < v i) : 0 < cost e v := by
  apply lt_of_lt_of_le (lt_min hi (ep i))
  refine le_ciInf fun n => ?_
  rcases lt_or_ge i n with hin | hni
  · exact ((min_le_left _ _).trans (le_head v hin)).trans (le_add_of_nonneg_right (ep n).le)
  · exact ((min_le_right _ _).trans (em hni)).trans (le_add_of_nonneg_left (head_nonneg v n))

/-- On a compact space a continuous identity into the new metric is a homeomorphism. -/
private theorem topology_eq {A : Type} [t : TopologicalSpace A] [CompactSpace A]
    (m : MetricSpace A)
    (h : ∀ x : A, ∀ ε > 0, ∀ᶠ y in 𝓝 x, @dist A m.toDist y x < ε) :
    t = m.toUniformSpace.toTopologicalSpace := by
  have hc : @Continuous A A t m.toUniformSpace.toTopologicalSpace id := by
    apply (@continuous_iff_continuousAt A A t m.toUniformSpace.toTopologicalSpace id).mpr
    intro x
    exact (@Metric.tendsto_nhds A A m.toPseudoMetricSpace (𝓝 x) id x).mpr (h x)
  have ht : @T2Space A m.toUniformSpace.toTopologicalSpace := by
    let _ := m
    infer_instance
  have he := @Continuous.isClosedEmbedding A A t m.toUniformSpace.toTopologicalSpace _ ht id hc
    Function.injective_id
  let tm := m.toUniformSpace.toTopologicalSpace
  have emb := @Topology.IsClosedEmbedding.toIsEmbedding A A t tm id he
  have ind := @Topology.IsEmbedding.toIsInducing A A t tm id emb
  exact (@Topology.IsInducing.eq_induced A A t tm id ind).trans (@induced_id A tm)

variable (P : ℕ → MG)

theorem continuous_head (x : ∀ i, P i) (n : ℕ) :
    Continuous (fun y : ∀ i, P i => head (fun i => dist (y i) (x i)) n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact ih.max ((continuous_apply n).dist continuous_const)

theorem head_self (x : ∀ i, P i) (n : ℕ) :
    head (fun i => dist (x i) (x i)) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [head, ih, dist_self, max_self]

@[instance_reducible] noncomputable def raw (e : ℕ → ℝ) (ep : ∀ n, 0 < e n) (e0 : e 0 = 1)
    (em : Antitone e) (elim : Tendsto e atTop (𝓝 0)) : MetricSpace (∀ i, P i) where
  dist x y := cost e (fun i => dist (x i) (y i))
  dist_self x := cost_eq ep e0 elim _ 0 le_rfl zero_le_one (fun i => (dist_self _).le)
    (fun i => add_nonneg dist_nonneg (ep _).le)
  dist_comm x y := by
    apply congrArg (cost e)
    funext i
    exact dist_comm _ _
  dist_triangle x y z := cost_triangle ep _ _ _ (fun i => dist_triangle (x i) (y i) (z i))
  eq_of_dist_eq_zero := by
    intro x y h
    funext i
    by_contra hne
    exact (cost_pos ep em (fun j => dist (x j) (y j)) i (dist_pos.mpr hne)).ne' h

theorem compatible [∀ i, CompactSpace (P i)]
    (e : ℕ → ℝ) (ep : ∀ n, 0 < e n) (e0 : e 0 = 1)
    (em : Antitone e) (elim : Tendsto e atTop (𝓝 0)) :
    (inferInstance : TopologicalSpace (∀ i, P i)) =
      (raw P e ep e0 em elim).toUniformSpace.toTopologicalSpace := by
  apply topology_eq
  intro x ε hε
  obtain ⟨n, hn⟩ := ((tendsto_order.mp elim).2 ε hε).exists
  have hc := (continuous_head P x n).add (continuous_const (y := e n))
  have hlt : head (fun i => dist (x i) (x i)) n + e n < ε := by
    rwa [head_self, zero_add]
  have he : ∀ᶠ y : ∀ i, P i in 𝓝 x, head (fun i => dist (y i) (x i)) n + e n < ε :=
    hc.continuousAt.tendsto.eventually (eventually_lt_nhds hlt)
  exact he.mono fun y hy => lt_of_le_of_lt (cost_le ep (fun i => dist (y i) (x i)) n) hy

end ProductMetric

open ProductMetric

/-- The exact product metric. One contraction per level, with the given loss bound,
suffices to recover each distance in the product. -/
theorem exists_product_metric (P : ℕ → MG) [∀ i, CompactSpace (P i)] (e : ℕ → ℝ)
    (ep : ∀ n, 0 < e n) (e0 : e 0 = 1) (em : Antitone e) (elim : Tendsto e atTop (𝓝 0)) :
    ∃ m : MetricSpace (∀ i, P i),
      m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
        (inferInstance : TopologicalSpace (∀ i, P i)) ∧
      (let _ := m
       Eligible (∀ i, P i) ∧ ∀ (x y : ∀ i, P i) (d : ℝ), d ≤ 1 →
        (∀ i, dist (x i) (y i) ≤ d) → (∀ i, d ≤ dist (x i) (y i) + e (i + 1)) →
          dist x y = d) := by
  let m := (raw P e ep e0 em elim).replaceTopology (compatible P e ep e0 em elim)
  refine ⟨m, rfl, ?_⟩
  let _ := m
  refine ⟨⟨inferInstance, inferInstance, inferInstance, ?_, ?_, ?_⟩, ?_⟩
  · intro x y
    change cost e (fun i => dist (x i) (y i)) ≤ 1
    apply (cost_le ep _ 0).trans
    simp [head, e0]
  · intro a x y
    change cost e (fun i => dist (a i * x i) (a i * y i)) = cost e (fun i => dist (x i) (y i))
    apply congrArg (cost e)
    funext i
    exact (P i).eligible.left _ _ _
  · intro a x y
    change cost e (fun i => dist (x i * a i) (y i * a i)) = cost e (fun i => dist (x i) (y i))
    apply congrArg (cost e)
    funext i
    exact (P i).eligible.right _ _ _
  · intro x y d h1 hu hl
    exact cost_eq ep e0 elim (fun i => dist (x i) (y i)) d
      (dist_nonneg.trans (hu 0)) h1 hu hl

end IU17101
