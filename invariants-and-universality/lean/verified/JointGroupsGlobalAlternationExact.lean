module
public import JointGroupsLocalAlternationExact

@[expose] public section
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

namespace AdditiveStages
variable {A D : Type u} [AddCommGroup A] [AddCommGroup D] (S : AdditiveStages A)

theorem eventually_mem_three (x y z : A) :
    ∃ N : ℕ, ∀ n ≥ N, x ∈ S.level n ∧ y ∈ S.level n ∧ z ∈ S.level n := by
  obtain ⟨i,hi⟩ := S.covers x
  obtain ⟨j,hj⟩ := S.covers y
  obtain ⟨k,hk⟩ := S.covers z
  exact ⟨max (max i j) k,fun n hn =>
    ⟨S.mono ((le_max_left i j).trans ((le_max_left _ _).trans hn)) hi,
      S.mono ((le_max_right i j).trans ((le_max_left _ _).trans hn)) hj,
      S.mono ((le_max_right _ _).trans hn) hk⟩⟩

def evaluateStages (t : ∀ n, S.level n →+ S.level n →+ D) (x y : A) (n : ℕ) : D := by
  classical
  exact if hx : x ∈ S.level n then if hy : y ∈ S.level n then t n ⟨x,hx⟩ ⟨y,hy⟩ else 0 else 0

theorem evaluateStages_in (t : ∀ n, S.level n →+ S.level n →+ D) {x y : A} {n : ℕ}
    (hx : x ∈ S.level n) (hy : y ∈ S.level n) :
    S.evaluateStages t x y n = t n ⟨x,hx⟩ ⟨y,hy⟩ := by simp [evaluateStages,hx,hy]

theorem evaluateStages_zero_left (t : ∀ n, S.level n →+ S.level n →+ D) (y : A) :
    S.evaluateStages t 0 y = 0 := by
  funext n
  classical
  by_cases hy : y ∈ S.level n
  · rw [S.evaluateStages_in t ((S.level n).zero_mem) hy]
    change t n 0 ⟨y,hy⟩ = _
    rw [map_zero]
    rfl
  · simp [evaluateStages,hy]

theorem evaluateStages_zero_right (t : ∀ n, S.level n →+ S.level n →+ D) (x : A) :
    S.evaluateStages t x 0 = 0 := by
  funext n
  classical
  by_cases hx : x ∈ S.level n
  · rw [S.evaluateStages_in t hx ((S.level n).zero_mem)]
    exact map_zero (t n ⟨x,hx⟩)
  · simp [evaluateStages,hx]

def buildStageForm (t : ∀ n, S.level n →+ S.level n →+ D) : A →+ A →+ SequenceQuotient D where
  toFun x := {
    toFun := fun y => sequenceMk (S.evaluateStages t x y)
    map_zero' := by rw [S.evaluateStages_zero_right t x,map_zero]
    map_add' := by
      intro y z
      rw [← map_add,sequenceMk_eq_iff]
      obtain ⟨N,hN⟩ := S.eventually_mem_three x y z
      refine ⟨N,fun n hn => ?_⟩
      obtain ⟨hx,hy,hz⟩ := hN n hn
      change S.evaluateStages t x (y+z) n = S.evaluateStages t x y n + S.evaluateStages t x z n
      rw [S.evaluateStages_in t hx ((S.level n).add_mem hy hz),
        S.evaluateStages_in t hx hy,S.evaluateStages_in t hx hz]
      exact map_add (t n ⟨x,hx⟩) ⟨y,hy⟩ ⟨z,hz⟩ }
  map_zero' := by
    apply AddMonoidHom.ext
    intro y
    change sequenceMk (S.evaluateStages t 0 y) = 0
    rw [S.evaluateStages_zero_left t y,map_zero]
  map_add' := by
    intro x z
    apply AddMonoidHom.ext
    intro y
    change sequenceMk (S.evaluateStages t (x+z) y) =
      sequenceMk (S.evaluateStages t x y) + sequenceMk (S.evaluateStages t z y)
    rw [← map_add,sequenceMk_eq_iff]
    obtain ⟨N,hN⟩ := S.eventually_mem_three x z y
    refine ⟨N,fun n hn => ?_⟩
    obtain ⟨hx,hz,hy⟩ := hN n hn
    change S.evaluateStages t (x+z) y n = S.evaluateStages t x y n + S.evaluateStages t z y n
    rw [S.evaluateStages_in t ((S.level n).add_mem hx hz) hy,
      S.evaluateStages_in t hx hy,S.evaluateStages_in t hz hy]
    exact DFunLike.congr_fun (map_add (t n) ⟨x,hx⟩ ⟨z,hz⟩) ⟨y,hy⟩

def glueStageForm [DivisibleBy D ℤ] (t : ∀ n, S.level n →+ S.level n →+ D) : A →+ A →+ D where
  toFun x := (diagonalRetraction D).comp (S.buildStageForm t x)
  map_zero' := by ext y; simp
  map_add' := by intro x z; ext y; simp

theorem glueStageForm_alternation [DivisibleBy D ℤ] (c : A →+ A →+ D)
    (t : ∀ n, S.level n →+ S.level n →+ D)
    (h : ∀ n (x y : S.level n), t n x y - t n y x = c x.val y.val) (x y : A) :
    S.glueStageForm t x y - S.glueStageForm t y x = c x y := by
  change diagonalRetraction D (sequenceMk (S.evaluateStages t x y)) -
      diagonalRetraction D (sequenceMk (S.evaluateStages t y x)) = _
  rw [← map_sub,← map_sub]
  have H : sequenceMk (S.evaluateStages t x y - S.evaluateStages t y x) =
      sequenceDiagonal D (c x y) := by
    apply (sequenceMk_eq_iff _ _).mpr
    obtain ⟨N,hN⟩ := S.eventually_mem_three x y y
    refine ⟨N,fun n hn => ?_⟩
    obtain ⟨hx,hy,_⟩ := hN n hn
    change S.evaluateStages t x y n - S.evaluateStages t y x n = c x y
    rw [S.evaluateStages_in t hx hy,S.evaluateStages_in t hy hx]
    exact h n ⟨x,hx⟩ ⟨y,hy⟩
  rw [H,diagonalRetraction_of]
end AdditiveStages

theorem StageCyclicPresentation.split_alternating {A D : Type u}
    [AddCommGroup A] [AddCommGroup D] [DivisibleBy D ℤ] {S : AdditiveStages A}
    {a : Cardinal.{u}} (Q : StageCyclicPresentation A S a)
    (c : A →+ A →+ D) (hc : ∀ x, c x x = 0) :
    ∃ t : A →+ A →+ D, ∀ x y, t x y - t y x = c x y := by
  choose t ht using fun n => Q.split_alternating_level c hc n
  exact ⟨S.glueStageForm t,S.glueStageForm_alternation c t ht⟩

#print axioms StageCyclicPresentation.split_alternating
end
end IU.Root.Ch17.JointGroups
