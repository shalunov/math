import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.Choose
import PID.SmithSequence

/-!
# Purity over a principal ideal domain

Use Smith normal form on the submodule spanned by the rows of a system.
Only the coefficient module is finite free. Neither module in the embedding
needs to be finitely generated.
-/

namespace PIDVariant
universe u v w z

def LinearSystem (R : Type u) (m n : ℕ) := Fin m → Fin n → R

variable {R : Type u} [CommRing R] {m n : ℕ}
variable {A : Type v} {B : Type w} {D : Type z}
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup D] [Module R D]

def LinearSystem.Solves (A : Type v) [AddCommGroup A] [Module R A]
    (M : LinearSystem R m n) (c : Fin m → A) (x : Fin n → A) : Prop :=
  ∀ i, (∑ j, M i j • x j) = c i

theorem LinearSystem.Solves.map {M : LinearSystem R m n} {c : Fin m → A} {x : Fin n → A}
    (h : M.Solves A c x) (f : A →ₗ[R] B) :
    M.Solves B (f ∘ c) (f ∘ x) := by
  intro i
  simpa only [Function.comp_apply, map_sum, map_smul] using congrArg f (h i)

/-- Purity with all finite matrices, including rectangular and empty ones. -/
def PureLinearEmbedding (e : A →ₗ[R] B) : Prop :=
  Function.Injective e ∧ ∀ m n (M : LinearSystem R m n) (c : Fin m → A),
    (∃ y, M.Solves B (e ∘ c) y) → ∃ x, M.Solves A c x

theorem PureLinearEmbedding.scalar {e : A →ₗ[R] B} (he : PureLinearEmbedding e)
    (d : R) (a : A) (h : ∃ b : B, d • b = e a) : ∃ x : A, d • x = a := by
  obtain ⟨b, hb⟩ := h
  let M : LinearSystem R 1 1 := fun _ _ => d
  obtain ⟨x, hx⟩ := he.2 1 1 M (fun _ => a)
    ⟨fun _ => b, fun _ => by simpa [M] using hb⟩
  exact ⟨x 0, by simpa [M] using hx 0⟩

theorem PureLinearEmbedding.comp {e : A →ₗ[R] B} {f : B →ₗ[R] D}
    (hf : PureLinearEmbedding f) (he : PureLinearEmbedding e) :
    PureLinearEmbedding (f.comp e) :=
  ⟨hf.1.comp he.1, fun m n M c h => he.2 m n M c (hf.2 m n M (e ∘ c) h)⟩

theorem PureLinearEmbedding.of_comp (e : A →ₗ[R] B) (f : B →ₗ[R] D)
    (h : PureLinearEmbedding (f.comp e)) : PureLinearEmbedding e := by
  refine ⟨fun _ _ h' => h.1 (congrArg f h'), fun m n M c h' => ?_⟩
  obtain ⟨y, hy⟩ := h'
  exact h.2 m n M c ⟨_, hy.map f⟩

theorem pure_of_leftInverse (e : A →ₗ[R] B) (r : B →ₗ[R] A)
    (h : Function.LeftInverse r e) : PureLinearEmbedding e := by
  refine ⟨h.injective, fun m n M c h' => ?_⟩
  obtain ⟨y, hy⟩ := h'
  have hrc : r ∘ e ∘ c = c := funext fun i => h (c i)
  have hs := hy.map r
  rw [hrc] at hs
  exact ⟨_, hs⟩

section PID
variable [IsDomain R] [IsPrincipalIdealRing R]

/-- Normalizing the row submodule of a finite free module reduces lifting
a solution to solving one scalar equation per Smith basis vector.
The other basis vectors can be sent to zero. -/
theorem smith_row_lift {V : Type*} [AddCommGroup V] [Module R V]
    {ι : Type*} [Finite ι] (basis : Module.Basis ι R V) (N : Submodule R V)
    (e : A →ₗ[R] B)
    (h : ∀ d : R, d ≠ 0 → ∀ a : A, (∃ b : B, d • b = e a) → ∃ x : A, d • x = a)
    (g : V →ₗ[R] B) (hg : N ≤ (LinearMap.range e).comap g) :
    ∃ f : V →ₗ[R] A, ∀ v ∈ N, e (f v) = g v := by
  classical
  obtain ⟨k, s⟩ := N.smithNormalForm basis
  have hdiag (i : Fin k) : ∃ x : A, s.a i • e x = g (s.bN i) := by
    have hd : s.a i ≠ 0 := by
      intro hz
      apply s.bN.ne_zero i
      apply Subtype.ext
      rw [s.snf i, hz, zero_smul]
      rfl
    obtain ⟨a, ha⟩ := (show g (s.bN i) ∈ LinearMap.range e from hg (s.bN i).property)
    obtain ⟨x, hx⟩ := h _ hd a ⟨g (s.bM (s.f i)), by rw [ha, s.snf, map_smul]⟩
    exact ⟨x, by rw [← map_smul, hx, ha]⟩
  choose x hx using hdiag
  let F := s.bM.constr R (Function.extend s.f x (fun _ => 0))
  have heq : (e.comp F).comp N.subtype = g.comp N.subtype := by
    apply s.bN.ext
    intro i
    change e (F (s.bN i)) = g (s.bN i)
    calc
      _ = e (F (s.a i • s.bM (s.f i))) := by rw [s.snf]
      _ = s.a i • e (x i) := by
        rw [map_smul, map_smul]
        simp only [F, Module.Basis.constr_basis, s.f.injective.extend_apply]
      _ = _ := hx i
  refine ⟨F, fun v hv => ?_⟩
  have hvv := DFunLike.congr_fun heq (⟨v, hv⟩ : N)
  simpa only [LinearMap.comp_apply, Submodule.subtype_apply] using hvv

theorem pure_of_scalar (e : A →ₗ[R] B) (hi : Function.Injective e)
    (h : ∀ d : R, d ≠ 0 → ∀ a : A, (∃ b : B, d • b = e a) → ∃ x : A, d • x = a) :
    PureLinearEmbedding e := by
  refine ⟨hi, fun m n M c h' => ?_⟩
  obtain ⟨y, hy⟩ := h'
  let g := Module.piEquiv (Fin n) R B y
  have hg (i : Fin m) : g (M i) = e (c i) := by
    unfold g
    rw [Module.piEquiv_apply_apply]
    exact hy i
  let N := Submodule.span R (Set.range M)
  have hN : N ≤ (LinearMap.range e).comap g := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact ⟨c i, (hg i).symm⟩
  obtain ⟨f, hf⟩ := smith_row_lift (Pi.basisFun R (Fin n)) N e h g hN
  obtain ⟨x, rfl⟩ := (Module.piEquiv (Fin n) R A).surjective f
  refine ⟨x, fun i => hi ?_⟩
  rw [← Module.piEquiv_apply_apply, hf _ (Submodule.subset_span ⟨i, rfl⟩), hg]

end PID

theorem finite_eventual_bound {ι : Type*} [Finite ι] (P : ι → ℕ → Prop)
    (h : ∀ i, ∃ N : ℕ, ∀ n ≥ N, P i n) : ∃ N : ℕ, ∀ n ≥ N, ∀ i, P i n := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  choose k hk using h
  exact ⟨Finset.univ.sup k, fun n hn i => hk i n ((Finset.le_sup (Finset.mem_univ i)).trans hn)⟩

theorem LinearSystem.sequence_eventual {M : LinearSystem R m n} {c : Fin m → ℕ → A}
    {x : Fin n → ℕ → A}
    (h : M.Solves (Reduced R A) (sequenceMk R A ∘ c) (sequenceMk R A ∘ x)) :
    ∃ N : ℕ, ∀ k ≥ N, M.Solves A (fun i => c i k) (fun j => x j k) := by
  apply finite_eventual_bound
  intro i
  have hi : sequenceMk R A (∑ j, M i j • x j) = sequenceMk R A (c i) := by
    simpa only [map_sum, map_smul, Function.comp_apply] using h i
  obtain ⟨k, hk⟩ := (sequenceMk_eq_iff R _ _).mp hi
  exact ⟨k, fun l hl => by simpa only [Finset.sum_apply, Pi.smul_apply] using hk l hl⟩

theorem sequenceDiagonal_pure (R : Type u) [CommRing R]
    (A : Type v) [AddCommGroup A] [Module R A] :
    PureLinearEmbedding (sequenceDiagonal R A) := by
  refine ⟨sequenceDiagonal_injective R A, fun m n M c h => ?_⟩
  obtain ⟨y, hy⟩ := h
  choose Y hY using fun j => sequenceMk_surjective R (y j)
  have hS : M.Solves (Reduced R A) (sequenceMk R A ∘ fun i _ => c i) (sequenceMk R A ∘ Y) := by
    have he : sequenceMk R A ∘ Y = y := funext hY
    rw [he]
    exact hy
  obtain ⟨N, hN⟩ := LinearSystem.sequence_eventual hS
  exact ⟨fun j => Y j N, hN N le_rfl⟩

#print axioms smith_row_lift
#print axioms pure_of_scalar
#print axioms sequenceDiagonal_pure

end PIDVariant
