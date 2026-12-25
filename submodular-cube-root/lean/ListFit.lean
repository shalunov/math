import Generalization
import Solution.Machine

/-!
Sections 5–8. The two trainers consume the supplied list in order, retaining
zeros, repetitions and ties. Each output row itself has nonnegative weight,
including when multiple rows carry the same mask.
-/
namespace CubeRoot
open Finset Cube.Fit Cube.Fit.Bounded

noncomputable def fitReal : Fitter ℝ := fun n S =>
  Cube.Fit.Bounded.sparse (List.finRange n) S.get

def fitRat : Fitter ℚ := fun n S =>
  Cube.Fit.Bounded.Rational.train (List.finRange n) S.get

private lemma atoms_nonneg {V I : Type} [DecidableEq V] [Fintype I]
    {A : I → Finset V} {v : I → ℚ} {k : ℚ}
    {sep : (I → ℚ) → (I → ℚ) → Finset V}
    (hv : ∀ i, 0 ≤ v i) (hk : 0 ≤ k) {e : Finset V × ℚ}
    (he : e ∈ Project.atoms A v k sep) : 0 ≤ e.2 := by
  have hmin (E : Finset V) : 0 ≤ Project.lightest A v E := by
    unfold Project.lightest
    split
    · rename_i h
      have hmem := min'_mem (Project.labels A v E) h
      obtain ⟨i, _, hi⟩ := mem_image.mp hmem
      exact hi ▸ hv i
    · exact le_rfl
  have hr (a b : I → ℚ) : 0 ≤ (Project.respond A v k sep a b).2 := by
    unfold Project.respond
    split
    · exact mul_nonneg (by unfold Project.width; positivity) (hmin _)
    · exact le_rfl
  have hrun (T : ℕ) : ∀ r ∈ (Project.run A v k sep T).atoms, 0 ≤ r.2 := by
    induction T with
    | zero => simp [Project.run]
    | succ T ih =>
      intro r hr'
      rw [Project.run, Project.step] at hr'
      rcases List.mem_cons.mp hr' with rfl | h
      · exact hr _ _
      · exact ih r h
  obtain ⟨r, hr', rfl⟩ := List.mem_map.mp he
  exact mul_nonneg (by unfold Project.scale; positivity) (hrun _ r hr')

private lemma block_nonneg {V I : Type} [DecidableEq V] [Fintype V] [Fintype I] [DecidableEq I]
    {vs : List V} {js : List I} {A : I → Finset V} {y : I → ℕ} {N : ℕ}
    {e : Finset V × ℚ} (he : e ∈ solveBlock vs js A y N) : 0 ≤ e.2 := by
  unfold solveBlock at he
  refine atoms_nonneg ?_ ?_ he
  · intro i
    unfold Cube.Fit.Learner.rationals
    positivity
  · unfold Cube.Fit.Learner.factor
    positivity

private lemma sparse_nonneg {n m : ℕ} (s : Cube.Fit.Sample (Fin n) m)
    (r : X n × ℝ) (hr : r ∈ sparse (List.finRange n) s) : 0 ≤ r.2 := by
  let v := fun i => (s i).2
  have groups := make_groups v (List.finRange m) List.mem_finRange _ le_rfl
  obtain ⟨z, hz, he⟩ := List.mem_flatMap.mp hr
  obtain ⟨e, he', rfl⟩ := List.mem_map.mp he
  have hpos := groups.key_pos ((mem_sort (· ≤ ·)).mp hz)
  unfold columns at he'
  exact mul_nonneg hpos.le (Rat.cast_nonneg.mpr (block_nonneg he'))

private lemma sparse_fit {n m : ℕ} (hn : 1 ≤ n) {f : X n → ℝ} (hf : Target f)
    (s : Cube.Fit.Sample (Fin n) m) (hs : ∀ i, (s i).2 = f (s i).1) (i : Fin m) :
    let h := evalAtoms (sparse (List.finRange n) s)
    f (s i).1 ≤ h (s i).1 ∧ h (s i).1 ≤ 81 * (k n : ℝ) * f (s i).1 := by
  let A := fun i => (s i).1
  have hf' : Cube.Target f := ⟨hf.1, fun h => hf.2.1 h, hf.2.2⟩
  have hn' : 0 < Fintype.card (Fin n) := by rw [Fintype.card_fin]; exact hn
  have h := Cube.Fit.Bounded.sample_fit (List.nodup_finRange n) List.mem_finRange hn' hf' A
  have hs' : s = Cube.Stat.observations f A := by
    funext j
    exact Prod.ext rfl (hs j)
  have hh : evalAtoms (sparse (List.finRange n) s) (A i) =
      Cube.coverage ((train (List.finRange n) (Cube.Stat.observations f A)).combine
        (Cube.Stat.observations f A)) (A i) := by
    rw [hs']
    exact h.2.2.1 (A i)
  have hk : Cube.Stat.kappa (Fin n) = k n := by
    unfold Cube.Stat.kappa
    rw [Fintype.card_fin]
    rfl
  dsimp only
  rw [hh, ← hk]
  exact h.2.1 i

lemma evalCover_real {n : ℕ} (out : Rows ℝ n) (A : X n) :
    evalCover exactReal out A = evalAtoms out A := by
  simp [evalCover, exactReal, evalAtoms, Cube.hit, disjoint_iff_inter_eq_empty,
    ← not_nonempty_iff_eq_empty]

lemma evalCover_rat {n : ℕ} (out : Rows ℚ n) (A : X n) :
    evalCover rationalBits out A = evalAtoms (Rational.liftList out) A := by
  simp [evalCover, rationalBits, evalAtoms, Rational.liftList, List.map_map,
    Function.comp_def, Cube.hit, disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]

/-- The supplied rows alone determine this fit on every consistent real sample. -/
theorem real_fit : FitsSamples exactReal fitReal := by
  intro n hn f hf S hS
  refine ⟨sparse_nonneg S.get, ?_⟩
  intro r hr
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hr
  rw [evalCover_real]
  exact sparse_fit hn hf S.get (fun j => hS _ (S.get_mem j)) i

/-- The target is real-valued. Rationality is required only on the input rows. -/
theorem rat_fit : FitsSamples rationalBits fitRat := by
  intro n hn f hf S hS
  have lifted := Rational.train_eq (List.finRange n) S.get
  constructor
  · intro r hr
    have hmem : (r.1, (r.2 : ℝ)) ∈ sparse (List.finRange n) (Rational.liftSample S.get) := by
      rw [← lifted]
      exact List.mem_map.mpr ⟨r, hr, rfl⟩
    exact sparse_nonneg _ _ hmem
  · intro r hr
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hr
    rw [evalCover_rat, fitRat, lifted]
    exact sparse_fit hn hf (Rational.liftSample S.get) (fun j => hS _ (S.get_mem j)) i

end CubeRoot
