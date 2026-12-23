module
public import JointGroupsArbitraryCyclicStagesExact

@[expose] public section
open scoped Cardinal BigOperators
universe u v
namespace IU.Root.Ch17.JointGroups
noncomputable section

def IntegerSystem (m n : ℕ) := Fin m → Fin n → ℤ

def IntegerSystem.Solves (A : Type u) [AddCommGroup A] {m n : ℕ}
    (M : IntegerSystem m n) (c : Fin m → A) (x : Fin n → A) : Prop :=
  ∀ i, (∑ j, M i j • x j) = c i

theorem IntegerSystem.Solves.map {A : Type u} {B : Type v} [AddCommGroup A] [AddCommGroup B]
    {m n : ℕ} {M : IntegerSystem m n} {c : Fin m → A} {x : Fin n → A}
    (h : M.Solves A c x) (f : A →+ B) :
    M.Solves B (f ∘ c) (f ∘ x) := by
  intro i
  simpa only [Function.comp_apply,map_sum,map_zsmul] using congrArg f (h i)

def PureAddEmbedding {A : Type u} {B : Type v} [AddCommGroup A] [AddCommGroup B]
    (e : A →+ B) : Prop :=
  Function.Injective e ∧ ∀ m n (M : IntegerSystem m n) (c : Fin m → A),
    (∃ y, M.Solves B (e ∘ c) y) → ∃ x, M.Solves A c x

theorem finite_eventual_bound {ι : Type u} [Finite ι] (P : ι → ℕ → Prop)
    (h : ∀ i, ∃ N : ℕ, ∀ n ≥ N, P i n) : ∃ N : ℕ, ∀ n ≥ N, ∀ i, P i n := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  choose k hk using h
  exact ⟨Finset.univ.sup k,fun n hn i => hk i n ((Finset.le_sup (Finset.mem_univ i)).trans hn)⟩

theorem IntegerSystem.sequence_eventual {A : Type u} [AddCommGroup A] {m n : ℕ}
    {M : IntegerSystem m n} {c : Fin m → ℕ → A} {x : Fin n → ℕ → A}
    (h : M.Solves (SequenceQuotient A) (sequenceMk ∘ c) (sequenceMk ∘ x)) :
    ∃ N : ℕ, ∀ k ≥ N, M.Solves A (fun i => c i k) (fun j => x j k) := by
  apply finite_eventual_bound
  intro i
  have hi : sequenceMk (∑ j, M i j • x j) = sequenceMk (c i) := by
    simpa only [map_sum,map_zsmul,Function.comp_apply] using h i
  obtain ⟨k,hk⟩ := (sequenceMk_eq_iff _ _).mp hi
  exact ⟨k,fun l hl => by simpa only [Finset.sum_apply,Pi.smul_apply] using hk l hl⟩

theorem IntegerSystem.sequence_of_eventual {A : Type u} [AddCommGroup A] {m n : ℕ}
    {M : IntegerSystem m n} {c : Fin m → ℕ → A} {x : Fin n → ℕ → A}
    (h : ∃ N : ℕ, ∀ k ≥ N, M.Solves A (fun i => c i k) (fun j => x j k)) :
    M.Solves (SequenceQuotient A) (sequenceMk ∘ c) (sequenceMk ∘ x) := by
  intro i
  simp only [Function.comp_apply,← map_zsmul,← map_sum]
  apply (sequenceMk_eq_iff _ _).mpr
  obtain ⟨N,hN⟩ := h
  exact ⟨N,fun k hk => by simpa only [Finset.sum_apply,Pi.smul_apply] using hN k hk i⟩

theorem sequenceDiagonal_pure {A : Type u} [AddCommGroup A] :
    PureAddEmbedding (sequenceDiagonal A) := by
  refine ⟨sequenceDiagonal_injective A,fun m n M c h => ?_⟩
  obtain ⟨y,hy⟩ := h
  choose Y hY using fun j => sequenceMk_surjective (y j)
  have hS : M.Solves (SequenceQuotient A) (sequenceMk ∘ fun i _ => c i) (sequenceMk ∘ Y) := by
    have he : sequenceMk ∘ Y = y := funext hY
    rw [he]
    exact hy
  obtain ⟨N,hN⟩ := IntegerSystem.sequence_eventual hS
  exact ⟨fun j => Y j N,hN N le_rfl⟩

theorem AdditiveStages.seqEmbedding_pure {A L : Type u} [AddCommGroup A] [AddCommGroup L]
    (S : AdditiveStages A) (e : ∀ k, S.level k →+ L) (r : ∀ k, L →+ S.level k)
    (hR : ∀ k x, r k (e k x) = x) : PureAddEmbedding (S.seqEmbedding e) := by
  refine ⟨S.seqEmbedding_injective e (fun k => (show Function.LeftInverse (r k) (e k) from hR k).injective),
    fun m n M c h => ?_⟩
  obtain ⟨y,hy⟩ := h
  choose Y hY using fun j => sequenceMk_surjective (y j)
  have hS : M.Solves (SequenceQuotient L) (sequenceMk ∘ S.threadValue e ∘ c)
      (sequenceMk ∘ Y) := by
    have he : sequenceMk ∘ Y = y := funext hY
    rw [he]
    exact hy
  obtain ⟨K,hK⟩ := IntegerSystem.sequence_eventual hS
  obtain ⟨N,hN⟩ := finite_eventual_bound (fun i k => c i ∈ S.level k) (fun i => by
    obtain ⟨ki,hki⟩ := S.covers (c i)
    exact ⟨ki,fun l hl => S.mono hl hki⟩)
  let l := max K N
  have hEl (i : Fin m) := hN l (le_max_right _ _) i
  have hC (i : Fin m) :
      r l (S.threadValue e (c i) l) = ⟨c i,hEl i⟩ := by
    rw [S.threadValue_in e (c i) l (hEl i),hR]
  have hv := (hK l (le_max_left _ _)).map (r l)
  have hv' := hv.map (S.level l).subtype
  refine ⟨fun j => ((r l (Y j l)) : A),fun i => ?_⟩
  have hi := hv' i
  simp only [Function.comp_apply,hC] at hi
  exact hi

#print axioms sequenceDiagonal_pure
#print axioms AdditiveStages.seqEmbedding_pure
end
end IU.Root.Ch17.JointGroups
