import IU1077LocallyFinite
set_option autoImplicit false
open scoped Classical
namespace IU1077.Tower
noncomputable section
open Function Set Subgroup
variable {G : Type} [Group G] (A : Tower G)

/-- Equalities of finitely many pairs of source words hold simultaneously
at a single sufficiently large stage. -/
theorem common_stage {I : Type} [Finite I] (u v : I → G)
    (he : ∀ i, A.toLimit (u i) = A.toLimit (v i)) :
    ∃ m, ∀ n ≥ m, ∀ i, A.atStage n (u i) = A.atStage n (v i) := by
  choose k hk using fun i => A.eventually_eq.mp (he i)
  obtain ⟨m,hm⟩ := Finite.exists_le k
  exact ⟨m,fun _ hn i => congrArg (A.push ((hm i).trans hn)) (hk i)⟩

/-- The entire multiplication table of a finite subgroup of the limit
lifts to a finite stage. An assigned source lift of a marked element is
also realized literally. -/
theorem lift_finite (F : Subgroup A.Limit) [Finite F] (g : G)
    (hg : A.toLimit g ∈ F) :
    ∃ m, ∀ n ≥ m, ∃ a : F →* A.Stage n,
      (∀ x, A.finish n (a x) = x.val) ∧ a ⟨A.toLimit g,hg⟩ = A.atStage n g := by
  choose f hf using fun x : F => QuotientGroup.mk'_surjective A.total x.val
  change ∀ x : F, A.toLimit (f x) = x.val at hf
  obtain ⟨k,hk⟩ := A.common_stage (fun p : F × F => f (p.1*p.2))
    (fun p => f p.1 * f p.2) (fun p => by rw [map_mul,hf,hf,hf]; rfl)
  obtain ⟨l,hl⟩ := A.eventually_eq.mp
    (show A.toLimit (f ⟨_,hg⟩) = A.toLimit g from hf _)
  refine ⟨max k l,fun n hn => ?_⟩
  let a : F →* A.Stage n := MonoidHom.mk' (fun x => A.atStage n (f x)) (by
    intro x y
    rw [← map_mul]
    exact hk n ((le_max_left _ _).trans hn) (x,y))
  exact ⟨a,hf,congrArg (A.push ((le_max_right _ _).trans hn)) hl⟩

theorem lift_size (F : Subgroup A.Limit) [Finite F] (g : G)
    (hg : A.toLimit g ∈ F) :
    ∃ m, ∀ n ≥ m, ∃ K : Subgroup (A.Stage n), Finite K ∧
      A.atStage n g ∈ K ∧ Nat.card F = Nat.card K := by
  obtain ⟨m,hm⟩ := A.lift_finite F g hg
  refine ⟨m,fun n hn => ?_⟩
  obtain ⟨a,ha,he⟩ := hm n hn
  have hi : Injective a := by
    intro x y hxy
    exact Subtype.ext ((ha x).symm.trans ((congrArg (A.finish n) hxy).trans (ha y)))
  let e := MonoidHom.ofInjective hi
  exact ⟨a.range,Finite.of_surjective e e.surjective,⟨_,he⟩,Nat.card_congr e.toEquiv⟩

/-- An infinite proper subgroup would force arbitrarily large finite
subgroups through the *same surviving element*, at all sufficiently late
stages for each requested cardinality. -/
theorem unbounded_finite
    (hl : ∀ K : Subgroup A.Limit, K.FG → K ≠ ⊤ → Finite K)
    (P : Subgroup A.Limit) (hp : P ≠ ⊤) (hi : Infinite P)
    (g : G) (hg : A.toLimit g ∈ P) (b : ℕ) :
    ∃ m, ∀ n ≥ m, ∃ K : Subgroup (A.Stage n), Finite K ∧
      A.atStage n g ∈ K ∧ b ≤ Nat.card K := by
  let f : Fin b → A.Limit := fun j => (Infinite.natEmbedding P j.val).val
  let S := insert (A.toLimit g) (range f)
  let F := closure S
  have hf : F.FG := (Subgroup.fg_iff _).mpr ⟨S,rfl,(finite_range _).insert _⟩
  have hle : F ≤ P := by
    apply (closure_le _).mpr
    rintro x (h|⟨j,rfl⟩)
    · exact (show x = _ from h) ▸ hg
    exact (Infinite.natEmbedding P j.val).property
  have := hl F hf (fun h => hp (top_unique (h.ge.trans hle)))
  let a : Fin b → F := fun i => ⟨f i,subset_closure (Or.inr (mem_range_self i))⟩
  have hinj : Injective a := by
    intro i j hij
    exact Fin.ext ((Infinite.natEmbedding P).injective (Subtype.ext (congrArg (Subtype.val : F → A.Limit) hij)))
  have hcard := Nat.card_le_card_of_injective a hinj
  rw [Nat.card_fin] at hcard
  obtain ⟨m,hm⟩ := A.lift_size F g (subset_closure (Or.inl rfl))
  refine ⟨m,fun n hn => ?_⟩
  obtain ⟨K,hk,ha,he⟩ := hm n hn
  exact ⟨K,hk,ha,hcard.trans he.le⟩

theorem finite_proper
    (hl : ∀ K : Subgroup A.Limit, K.FG → K ≠ ⊤ → Finite K)
    (hb : ∀ g : G, A.toLimit g ≠ 1 → ∃ b m : ℕ, ∀ n ≥ m, ∀ K : Subgroup (A.Stage n),
      Finite K → A.atStage n g ∈ K → Nat.card K ≤ b) : QuasiFinite A.Limit := by
  intro P hp
  by_contra hi
  have hin : Infinite P := ⟨hi⟩
  have hn : P ≠ ⊥ := by
    intro e
    exact hi (by rw [e]; infer_instance)
  obtain ⟨⟨x,hx⟩,hne⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hn
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective A.total x
  obtain ⟨b,i,hb⟩ := hb g (fun e => hne (Subtype.ext e))
  obtain ⟨j,hj⟩ := A.unbounded_finite hl P hp hin g hx (b+1)
  obtain ⟨K,hk,ha,hs⟩ := hj (max i j) (le_max_right _ _)
  exact Nat.not_succ_le_self _ (hs.trans (hb _ (le_max_left _ _) K hk ha))

end
end IU1077.Tower
