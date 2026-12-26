import IU931BinaryUniform
import IU931TailObstruction

/-! Binary subcubes of a thinned fan. -/
namespace InvariantsUniversality.ProductsAndOrbit931

open Set Function Filter
open JPCube (Cantor)
open HKLColoring (graphOf)
open scoped ENNReal

universe u w
variable {a : ℕ → ℕ} {G : Type w} [Group G] [MetricSpace G] [CompleteSpace G]
  [PolishSpace G] [IsTopologicalGroup G]
  {X : Type u} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
  [MulAction G X] [ContinuousSMul G X]

/-- Small isolated changes at a fixed reference point imply equivalence
of the two full branches. The transfer estimates act at adjacent cuts. -/
theorem thinned_binary
    (bor : MeasurableSet (graphOf (orbitRel G (X := X))))
    (ri : ∀ g a b : G, dist (a * g) (b * g) = dist a b)
    (classif : OrbitCompact.Classifiable (orbitRel G (X := X)))
    (ψ : Fan a → X) (cψ : Continuous ψ)
    (fo : ∀ n (x y : Fan a), (∀ j ≥ n, x j = y j) → orbitRel G (ψ x) (ψ y))
    (P : ∀ r : ℝ, 0 < r → ∃ N, ∀ n ≥ N, ∀ b c d e : Fan a,
      (∀ j < n, b j = c j) → (∀ j < n, d j = e j) →
      (∀ j ≥ n, b j = d j) → (∀ j ≥ n, c j = e j) →
      transportDist G (ψ b) (ψ c) < ENNReal.ofReal (r/2) →
      transportDist G (ψ d) (ψ e) < ENNReal.ofReal r)
    (T : ∀ r : ℝ, 0 < r → ∃ N, ∀ n ≥ N, ∀ b c d e : Fan a,
      (∀ j ≥ n, b j = c j) → (∀ j ≥ n, d j = e j) →
      (∀ j < n, b j = d j) → (∀ j < n, c j = e j) →
      transportDist G (ψ b) (ψ c) < ENNReal.ofReal (r/2) →
      transportDist G (ψ d) (ψ e) < ENNReal.ofReal r)
    (ρ x y : Fan a)
    (small : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      transportDist G (ψ (update ρ n (x n))) (ψ (update ρ n (y n))) < ENNReal.ofReal ε) :
    orbitRel G (ψ x) (ψ y) := by
  let A : Cantor → Fan a := fun b i => if b i then y i else x i
  have continuousA : Continuous A := by
    apply continuous_pi
    intro i
    have ci : Continuous (fun b : Bool => if b then y i else x i) := continuous_of_discreteTopology
    exact ci.comp (continuous_apply i)
  have digit {b c : Cantor} {j : ℕ} (h : b j = c j) : A b j = A c j := by
    simp only [A, h]
  have uniform (ε : ℝ≥0∞) (he : 0 < ε) : ∀ᶠ n in atTop, ∀ b : Cantor,
      transportDist G (ψ (A b)) (ψ (A (JPCube.flip {n} b))) < ε := by
    let r := (min ε 1).toReal
    have fin : min ε 1 ≠ ⊤ := ((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne
    have hr : 0 < r := ENNReal.toReal_pos (lt_min he zero_lt_one).ne' fin
    have bound : ENNReal.ofReal r ≤ ε := (ENNReal.ofReal_toReal fin).trans_le (min_le_left _ _)
    obtain ⟨k, pre⟩ := P r hr
    obtain ⟨l, post⟩ := T (r/2) (half_pos hr)
    filter_upwards [eventually_ge_atTop k, eventually_ge_atTop l,
      small (r/2/2) (half_pos (half_pos hr))] with n hk hl single
    intro b
    let c := JPCube.flip {n} b
    have same (j : ℕ) (ne : j ≠ n) : A b j = A c j := by
      apply digit
      simp [c, JPCube.flip, ne]
    let mid (z : Fan a) : Fan a := fun j => if j < n then ρ j else z j
    have before (z : Fan a) (j : ℕ) (hj : j < n+1) :
        update ρ n (z n) j = mid z j := by
      rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl | lt
      · simp [mid]
      · simp [mid, lt, lt.ne]
    have cost : transportDist G (ψ (update ρ n (A b n))) (ψ (update ρ n (A c n))) <
        ENNReal.ofReal (r/2/2) := by
      cases e : b n with
      | false => simpa [A, c, JPCube.flip, e] using single
      | true =>
        rw [transport_symm ri]
        simpa [A, c, JPCube.flip, e] using single
    have transfer := post (n+1) (Nat.le_succ_of_le hl)
      (update ρ n (A b n)) (update ρ n (A c n)) (mid (A b)) (mid (A c))
      (fun j hj => by simp only [update_of_ne (Nat.ne_of_gt hj)])
      (fun j hj => by
        have lt : n < j := hj
        simp only [mid, ite_eq_right lt.not_gt, same j lt.ne'])
      (before _) (before _) cost
    refine (pre n hk (mid (A b)) (mid (A c)) (A b) (A c) ?_ ?_ ?_ ?_ transfer).trans_le bound
    · exact fun _ h => (ite_eq_left h).trans (ite_eq_left h).symm
    · exact fun _ h => same _ h.ne
    · exact fun _ h => ite_eq_right h.not_gt
    · exact fun _ h => ite_eq_right h.not_gt
  obtain ⟨b, large⟩ := tail_obstruction ri classif (cψ.comp continuousA) uniform
  by_contra ne
  apply large
  apply binary_meagre bor ri (cψ.comp continuousA) _ _ _ _ (ψ (A b))
  · intro r hr
    obtain ⟨k, pre⟩ := P r hr
    exact ⟨k, fun n hn b c d e h₁ h₂ h₃ h₄ => pre n hn (A b) (A c) (A d) (A e)
      (fun j h => digit (h₁ j h)) (fun j h => digit (h₂ j h))
      (fun j h => digit (h₃ j h)) (fun j h => digit (h₄ j h))⟩
  · intro r hr
    obtain ⟨k, post⟩ := T r hr
    exact ⟨k, fun n hn b c d e h₁ h₂ h₃ h₄ => post n hn (A b) (A c) (A d) (A e)
      (fun j h => digit (h₁ j h)) (fun j h => digit (h₂ j h))
      (fun j h => digit (h₃ j h)) (fun j h => digit (h₄ j h))⟩
  · exact fun n d e h => fo n (A d) (A e) fun j hj => digit (h j hj)
  · exact ne

end InvariantsUniversality.ProductsAndOrbit931
