import IU931Reindex
import IU931Orbit

/-! Grebík §7, the forward homomorphism after Lemma 7.3. -/
namespace InvariantsUniversality.ProductsAndOrbit931
open Set Filter CubeTrace Relation
open JPCube (Cantor)
open scoped Topology

universe u w
variable {X : Type u}

/-- Erase loops, since the image of a bit path may have repeated vertices. -/
theorem simple_chain {r : X → X → Prop} {A : Set X} {x y : X}
    (hx : x ∈ A) (p : ReflTransGen (fun a b => a ∈ A ∧ b ∈ A ∧ r a b) x y) :
    ∃ l : List X, (x :: l).Nodup ∧ (x :: l).getLast? = some y ∧
      (∀ z ∈ x :: l, z ∈ A) ∧ (x :: l).IsChain r := by
  induction p using ReflTransGen.head_induction_on with
  | refl => exact ⟨[], by simp, rfl, by simpa using hx, .singleton y⟩
  | @head a b hab _ ih =>
    obtain ⟨l, nd, last, mem, edges⟩ := ih hab.2.1
    by_cases ha : a ∈ b :: l
    · obtain ⟨s, t, eq⟩ := List.append_of_mem ha
      rw [eq] at nd last mem edges
      rw [List.getLast?_append_of_ne_nil s (List.cons_ne_nil _ _)] at last
      exact ⟨t, nd.of_append_right, last, fun z hz => mem z (List.mem_append_right s hz),
        edges.right_of_append⟩
    · exact ⟨b :: l, .cons ha nd, List.getLast?_cons_cons.trans last,
        fun z hz => (List.mem_cons.mp hz).elim (fun e => e.symm ▸ hx) (mem z),
        .cons_cons hab.2.2 edges⟩

noncomputable def delta (G : Type w) [Group G] [MetricSpace G] (i : ℕ) : Set G :=
  Metric.ball 1 ((1 / 2 : ℝ) ^ i)

def initialCylinder (k : ℕ → ℕ) (i : ℕ) (x : Cantor) : Set Cantor :=
  {a | ∀ n < Nat.nth (fun j => k j = i) 0, a n = x n}

variable {G : Type w} [Group G] [MulAction G X]

def move (V : Set G) (x y : X) : Prop :=
  ∃ g ∈ V, g • x = y

/-- The oriented one-bit graphs Gₛ land in R(Vᵢ) ∖ R(Vᵢ₊₁), with i = k n. -/
def refinedEdges (k : ℕ → ℕ) (V : ℕ → Set G) (φ : Cantor → X) : Prop :=
  ∀ (n : ℕ) (a b : Cantor), a n = false → b n = true → (∀ j, j ≠ n → a j = b j) →
    move (V (k n)) (φ a) (φ b) ∧ ¬ move (V (k n + 1)) (φ a) (φ b)

/-- No finite injective chain in A with consecutive Δₘ-jumps and
endpoints outside R(Δᵢ). This is Hᵢ,ₘ-independence in Definition 2.4. -/
def HIndependent (G : Type w) [Group G] [MetricSpace G] [MulAction G X]
    (i m : ℕ) (A : Set X) : Prop :=
  ∀ (x y : X) (l : List X), (x :: l).Nodup → (x :: l).getLast? = some y →
    (∀ z ∈ x :: l, z ∈ A) → (x :: l).IsChain (move (delta G m)) → move (delta G i) x y

variable [MetricSpace G]

theorem delta_reverse (ri : ∀ g a b : G, dist (a * g) (b * g) = dist a b)
    {i : ℕ} {x y : X} (h : move (delta G i) x y) : move (delta G i) y x := by
  obtain ⟨g, hg, rfl⟩ := h
  refine ⟨g⁻¹, ?_, inv_smul_smul _ _⟩
  have he : dist g⁻¹ 1 = dist g 1 := by
    rw [← ri g g⁻¹ 1, inv_mul_cancel, one_mul, dist_comm]
  exact Metric.mem_ball.mpr (he ▸ Metric.mem_ball.mp hg)

variable {k : ℕ → ℕ} {V : ℕ → Set G} {φ : Cantor → X}

theorem one_row_move (ri : ∀ g a b : G, dist (a * g) (b * g) = dist a b)
    (edge : refinedEdges k V φ) {i m : ℕ} (hV : V i ⊆ delta G m)
    {x y : Cantor} (ind : HIndependent G i m (φ '' initialCylinder k i x))
    (path : ReflTransGen (rowEdge k i x) x y) : move (delta G i) (φ x) (φ y) := by
  let A := φ '' initialCylinder k i x
  have up (n : ℕ) (a b : Cantor) (hn : k n = i) (ha : a n = false) (hb : b n = true)
      (same : ∀ j, j ≠ n → a j = b j) : move (delta G m) (φ a) (φ b) := by
    obtain ⟨g, hg, he⟩ := (edge n a b ha hb same).1
    rw [hn] at hg
    exact ⟨g, hV hg, he⟩
  have map : ReflTransGen (fun a b => a ∈ A ∧ b ∈ A ∧ move (delta G m) a b) (φ x) (φ y) := by
    induction path with
    | refl => exact .refl
    | @tail a b _ hab ih =>
      refine ih.tail ⟨⟨a, fun _ h => (rowEdge_prefix hab h).1, rfl⟩,
        ⟨b, fun _ h => (rowEdge_prefix hab h).2, rfl⟩, ?_⟩
      obtain ⟨n, hn, diff, same⟩ := hab.2
      cases ha : a n <;> cases hb : b n
      · exact (diff (ha.trans hb.symm)).elim
      · exact up n a b hn ha hb same
      · exact delta_reverse ri (up n b a hn hb ha (fun j hj => (same j hj).symm))
      · exact (diff (ha.trans hb.symm)).elim
  obtain ⟨l, nd, last, mem, chain⟩ := simple_chain (r := move (delta G m)) (A := A)
    ⟨x, fun _ _ => rfl, rfl⟩ map
  exact ind _ _ l nd last mem chain

variable [CompleteSpace G] [TopologicalSpace X] [T2Space X] [ContinuousSMul G X]

/-- The partial products gₙ₋₁ ⋯ g₀ form a Cauchy sequence by the actual
geometric bounds. Their limit sends the initial point to the given limit. -/
theorem orbit_of_delta_steps (ri : ∀ g a b : G, dist (a * g) (b * g) = dist a b)
    {z : ℕ → X} {y : X} (lim : Tendsto z atTop (𝓝 y))
    (steps : ∀ i, move (delta G i) (z i) (z (i+1))) : orbitRel G (z 0) y := by
  choose g hg act using steps
  let p : ℕ → G := Nat.rec 1 (fun n a => g n * a)
  have hact (n : ℕ) : p n • z 0 = z n := by
    induction n with
    | zero => exact one_smul G _
    | succ n ih =>
      change (g n * p n) • z 0 = z (n+1)
      rw [mul_smul, ih, act]
  have hc : CauchySeq p := by
    apply cauchySeq_of_le_geometric (1/2) 1 (by norm_num)
    intro n
    change dist (p n) (g n * p n) ≤ 1 * (1/2 : ℝ)^n
    rw [one_mul, dist_comm]
    calc
      dist (g n * p n) (p n) = dist (g n * p n) (1 * p n) := by rw [one_mul]
      _ = dist (g n) 1 := ri _ _ _
      _ ≤ (1/2 : ℝ)^n := (Metric.mem_ball.mp (hg n)).le
  obtain ⟨h, hh⟩ := cauchySeq_tendsto_of_complete hc
  have hz : Tendsto (fun n => p n • z 0) atTop (𝓝 (h • z 0)) :=
    hh.smul tendsto_const_nhds
  exact ⟨h, tendsto_nhds_unique (hz.congr' (Eventually.of_forall hact)) lim⟩

/-- Grebík §7, first claim after Lemma 7.3. Only right invariance of
the fixed complete metric is needed for this implication. -/
theorem grebik_forward (ri : ∀ g a b : G, dist (a * g) (b * g) = dist a b)
    (hk : ∀ i, {n | k n = i}.Infinite) (cont : Continuous φ) (edge : refinedEdges k V φ)
    (ind : ∀ i, ∃ m, V i ⊆ delta G m ∧
      ∀ x : Cantor, HIndependent G i m (φ '' initialCylinder k i x)) :
    Continuous (φ ∘ readRows k) ∧ ∀ c d, E3 c d →
      orbitRel G (φ (readRows k c)) (φ (readRows k d)) := by
  have h := cont.comp (continuous_readRows k)
  refine ⟨h, ?_⟩
  intro c d he
  let z := (φ ∘ readRows k) ∘ rowApprox c d
  have hz : Tendsto z atTop (𝓝 (φ (readRows k d))) :=
    (h.tendsto d).comp (tendsto_rowApprox c d)
  have steps (i : ℕ) : move (delta G i) (z i) (z (i+1)) := by
    obtain ⟨m, sub, independent⟩ := ind i
    exact one_row_move ri edge sub (independent _) (rowApprox_chain hk he i)
  have result := orbit_of_delta_steps ri hz steps
  simpa only [z, Function.comp_apply, rowApprox_zero] using result

end InvariantsUniversality.ProductsAndOrbit931
