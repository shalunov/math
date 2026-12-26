import IU931CZeroGroup
import IU931FiniteTurbulence

/-! Adjacent swaps connect every sufficiently late finite factor by moves
in any prescribed identity neighbourhood of the displacement group. -/

namespace InvariantsUniversality.ProductsAndOrbit931
open Set Function Topology Filter

variable {Z : ℕ → Type} [∀ n, Fintype (Z n)] [∀ n, MetricSpace (Z n)] {a : ℕ → ℕ}

theorem czero_finite_moves (e : ∀ n, Fin (a n + 2) ≃ Z n)
    (mesh : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i j : Fin (a n + 2),
      i.val + 1 = j.val → dist (e n i) (e n j) < ε) :
    FiniteMoves (CZeroGroup Z) Z := by
  intro W hW
  obtain ⟨δ, pos, small⟩ := CZeroGroup.swap_mem hW
  obtain ⟨N, hN⟩ := eventually_atTop.mp (mesh δ pos)
  refine ⟨N, fun n hn x z => ?_⟩
  let R (u v : ∀ i, Z i) :=
    (∀ j, j ≠ n → u j = v j) ∧ ∃ g ∈ W, g • u = v
  let p (i : Fin (a n + 2)) := update x n (e n i)
  have step (i j : Fin (a n + 2)) (h : dist (e n i) (e n j) < δ) : R (p i) (p j) := by
    refine ⟨fun m hm => ?_, CZeroGroup.swap n (e n i) (e n j), small n _ _ h, ?_⟩
    · simp only [p, update_of_ne hm]
    · rw [CZeroGroup.swap_smul]
      simp only [p, update_self, ite_true, update_idem]
  have path (i : Fin (a n + 2)) :
      Relation.ReflTransGen R (p i) (p 0) ∧ Relation.ReflTransGen R (p 0) (p i) := by
    induction i using Fin.induction with
    | zero => exact ⟨.refl, .refl⟩
    | succ i ih =>
      have d := hN n hn i.castSucc i.succ rfl
      exact ⟨.head (step _ _ ((dist_comm _ _).trans_lt d)) ih.1, .tail ih.2 (step _ _ d)⟩
  have link := (path ((e n).symm (x n))).1.trans (path ((e n).symm z)).2
  simpa only [p, Equiv.apply_symm_apply, update_eq_self] using link

variable [∀ n, Nonempty (Z n)] [∀ n, MeasurableSpace (Z n)] [∀ n, BorelSpace (Z n)]

/-- A Borel reading respecting coordinate distances tending to zero up to
isomorphism has a nonmeagre isomorphism fiber. -/
theorem czero_turbulence (e : ∀ n, Fin (a n + 2) ≃ Z n)
    (mesh : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i j : Fin (a n + 2),
      i.val + 1 = j.val → dist (e n i) (e n j) < ε)
    {arity : ℕ → ℕ} (f : (∀ n, Z n) → OrbitCompact.RelModel arity) (mf : Measurable f)
    (hf : ∀ x y : (∀ n, Z n), Tendsto (fun n => dist (x n) (y n)) atTop (𝓝 0) →
      OrbitCompact.RelIso arity (f x) (f y)) :
    ∃ x, ¬ IsMeagre {y | OrbitCompact.RelIso arity (f x) (f y)} :=
  finite_turbulence (czero_finite_moves e mesh) f mf fun g x =>
    hf x (g • x) (CZeroGroup.tendsto_dist g x)

end InvariantsUniversality.ProductsAndOrbit931
