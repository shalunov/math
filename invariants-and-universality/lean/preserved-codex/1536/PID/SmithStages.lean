import PID.SmithGlue

/-!
# The pure embedding from growing stages

The stage embeddings need not agree on overlaps. Pad outside each stage
by zero. An equality in the reduced power holds at every sufficiently late
stage. Using a stage retraction reflects divisibility by each scalar, and
Smith normal form then gives full finite-system purity.
-/

namespace PIDVariant
noncomputable section
universe u v w
variable {R : Type u} [CommRing R] {A : Type v} {L : Type w}
  [AddCommGroup A] [Module R A] [AddCommGroup L] [Module R L]
  (S : ℕ → Submodule R A) (hm : Monotone S) (hc : ∀ x, ∃ n, x ∈ S n)
  (e : ∀ n, S n →ₗ[R] L)

def stageThread (x : A) (n : ℕ) : L := by
  classical
  exact if h : x ∈ S n then e n ⟨x,h⟩ else 0

theorem stageThread_in (x : A) (n : ℕ) (hx : x ∈ S n) :
    stageThread S e x n = e n ⟨x,hx⟩ := by simp [stageThread, hx]

include hm hc

theorem stage_eventual (x : A) : ∃ N : ℕ, ∀ k ≥ N, x ∈ S k := by
  obtain ⟨n, hx⟩ := hc x
  exact ⟨n, fun _ h => hm h hx⟩

def stageEmbedding : A →ₗ[R] Reduced R L where
  toFun x := sequenceMk R L (stageThread S e x)
  map_add' := by
    intro x y
    obtain ⟨n, hx⟩ := stage_eventual S hm hc x
    obtain ⟨m, hy⟩ := stage_eventual S hm hc y
    rw [← map_add, sequenceMk_eq_iff]
    refine ⟨max n m, fun k hk => ?_⟩
    have h₁ := hx k ((le_max_left n m).trans hk)
    have h₂ := hy k ((le_max_right n m).trans hk)
    change stageThread S e (x+y) k = stageThread S e x k + stageThread S e y k
    rw [stageThread_in S e (x+y) k ((S k).add_mem h₁ h₂),
      stageThread_in S e x k h₁, stageThread_in S e y k h₂]
    exact map_add (e k) ⟨x,h₁⟩ ⟨y,h₂⟩
  map_smul' := by
    intro d x
    obtain ⟨n, hx⟩ := stage_eventual S hm hc x
    change sequenceMk R L (stageThread S e (d • x)) = d • sequenceMk R L (stageThread S e x)
    rw [← map_smul, sequenceMk_eq_iff]
    refine ⟨n, fun k hk => ?_⟩
    rw [Pi.smul_apply, stageThread_in S e _ k ((S k).smul_mem d (hx k hk)),
      stageThread_in S e x k (hx k hk)]
    exact map_smul (e k) d ⟨x, hx k hk⟩

theorem stageEmbedding_injective (he : ∀ k, Function.Injective (e k)) :
    Function.Injective (stageEmbedding S hm hc e) := by
  intro x y h
  obtain ⟨n, hx⟩ := stage_eventual S hm hc x
  obtain ⟨m, hy⟩ := stage_eventual S hm hc y
  obtain ⟨p, hp⟩ := (sequenceMk_eq_iff R (stageThread S e x) (stageThread S e y)).mp h
  let k := max (max n m) p
  have h₁ := hx k ((le_max_left n m).trans (le_max_left _ _))
  have h₂ := hy k ((le_max_right n m).trans (le_max_left _ _))
  have hh := hp k (le_max_right _ _)
  rw [stageThread_in S e x k h₁, stageThread_in S e y k h₂] at hh
  exact congrArg Subtype.val (he k hh)

theorem stageEmbedding_pure [IsDomain R] [IsPrincipalIdealRing R]
    (p : ∀ n, L →ₗ[R] S n) (hp : ∀ n, Function.LeftInverse (p n) (e n)) :
    PureLinearEmbedding (stageEmbedding S hm hc e) := by
  apply pure_of_scalar _ (stageEmbedding_injective S hm hc e (fun n => (hp n).injective))
  rintro d _ x ⟨b, hb⟩
  obtain ⟨y, rfl⟩ := sequenceMk_surjective R b
  obtain ⟨n, hx⟩ := stage_eventual S hm hc x
  rw [← map_smul] at hb
  obtain ⟨m, hy⟩ := (sequenceMk_eq_iff R (d • y) (stageThread S e x)).mp hb
  let k := max m n
  have h₁ := hx k (le_max_right _ _)
  have h₂ := hy k (le_max_left _ _)
  rw [Pi.smul_apply, stageThread_in S e _ k h₁] at h₂
  have hh := congrArg (p k) h₂
  rw [map_smul, hp k _] at hh
  exact ⟨(p k (y k)).val, congrArg Subtype.val hh⟩

#print axioms stageEmbedding_pure
end
end PIDVariant
