import FiniteGluing

/-! Fusion of countably branching diagrams with a separate decoder
and arity at each level. All positions after a split retain their indices. -/
namespace InvariantsUniversality.ProductsAndOrbit931
open HKLTerminal (Baire)
open Filter
open scoped Topology

universe u

def treeBranch (s : ℕ → Baire) (m i : ℕ) (x : Baire) : Baire :=
  fun j => if j < m then s m j else if j = m then i else x j

private theorem diagonal_tendsto (d : ℕ → Baire) (b : ℕ → ℕ)
    (step : ∀ n j, b j ≤ n → d (n+1) j = d n j) :
    Tendsto d atTop (𝓝 (fun j => d (b j) j)) := by
  refine tendsto_pi_nhds.mpr fun j => tendsto_nhds_of_eventually_eq ?_
  filter_upwards [eventually_ge_atTop (b j)] with n hn
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih => exact (step n j hn).trans ih

/-- The vertex diagonal is continuous. Each wire diagonal is read only
after its birth and need not depend continuously on the remaining digits. -/
theorem hyper_limit {X : Type u} [TopologicalSpace X] [T2Space X]
    (v : Baire → X) (e : ℕ → ℕ → Baire → ℕ → X)
    (cv : Continuous v) (ce : ∀ m r, Continuous (e m r))
    (a : ℕ → ℕ) (s : ℕ → Baire)
    (p : ℕ → Baire → Baire) (q : ℕ → ℕ → Baire → Baire)
    (cp : ∀ n, Continuous (p n))
    (sp : ∀ n x j, j < n → p (n+1) x j = p n x j)
    (sq : ∀ n m, m < n → ∀ x j, j < n → q (n+1) m x j = q n m x j)
    (ed : ∀ n m, m < n → ∀ x i, e m (a m) (q n m x) i = v (p n (treeBranch s m i x))) :
    ∃ φ : Baire → X, Continuous φ ∧
      (∀ x y, (∀ n, p n x = p n y) → φ x = φ y) ∧ ∀ m x,
      (fun i => φ (treeBranch s m i x)) ∈ Set.range (e m (a m)) := by
  let P (x : Baire) : Baire := fun j => p (j+1) x j
  have cont : Continuous P := continuous_pi fun j => (continuous_apply j).comp (cp (j+1))
  have vp (x : Baire) : Tendsto (fun n => v (p n x)) atTop (𝓝 (v (P x))) :=
    (cv.tendsto _).comp (diagonal_tendsto (fun n => p n x) (fun j => j+1)
      (fun n j hj => sp n x j hj))
  refine ⟨v ∘ P, cv.comp cont, ?_, ?_⟩
  · intro x y eq
    exact congrArg v (show P x = P y from funext fun j => congrFun (eq (j+1)) j)
  intro m x
  let Q : Baire := fun j => q (max m j + 1) m x j
  have hq : Tendsto (fun n => q n m x) atTop (𝓝 Q) :=
    diagonal_tendsto _ (fun j => max m j + 1) fun n j hj =>
      sq n m (by omega) x j (by omega)
  refine ⟨Q, ?_⟩
  funext i
  have h : Tendsto (fun n => e m (a m) (q n m x) i) atTop (𝓝 (e m (a m) Q i)) :=
    tendsto_pi_nhds.mp (((ce m (a m)).tendsto Q).comp hq) i
  apply tendsto_nhds_unique h
  apply (tendsto_congr' _).mpr (vp (treeBranch s m i x))
  filter_upwards [eventually_gt_atTop m] with n hn
  exact ed n m hn x i

/-- Finite sequences occur as prefixes at arbitrarily late levels. -/
theorem rich_baire : ∃ s : ℕ → Baire, ∀ a (x : Baire),
    ∃ n ≥ a, ∀ j < a, s n j = x j := by
  let T := Σ l : ℕ, Fin l → ℕ
  let : Nonempty T := ⟨⟨0, Fin.elim0⟩⟩
  obtain ⟨d, hd⟩ := exists_surjective_nat T
  let fill (t : T) : Baire := fun j => if h : j < t.1 then t.2 ⟨j,h⟩ else 0
  refine ⟨fun n => fill (d (Nat.unpair n).1), ?_⟩
  intro a x
  obtain ⟨r, hr⟩ := hd ⟨a, fun i => x i.val⟩
  refine ⟨Nat.pair r a, Nat.right_le_pair r a, ?_⟩
  intro j hj
  simp only [Nat.unpair_pair, hr]
  exact dite_eq_left hj

end InvariantsUniversality.ProductsAndOrbit931
