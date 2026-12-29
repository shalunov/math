import G53Criterion
import G53Families
import G53Tail

/-! Edition XII A.5.3 and its invariant Borel restrictions. -/
noncomputable section
namespace G53
open Set Weiss

universe u
variable {X : Type u} [MeasurableSpace X] [StandardBorelSpace X] [MulAction Γ X]

/-- The restricted criterion requires finiteness and membership only on U. -/
theorem restricted_criterion (act : BorelAction Γ X)
    (U : Set X) (mbU : MeasurableSet U) (inv : ∀ (g : Γ) x, x ∈ U → g • x ∈ U)
    (A : ℕ → X → Set Sing) (fin : ∀ n x, x ∈ U → (A n x).Finite)
    (mb : ∀ n, MeasurableSet {z : X × Sing | z.1 ∈ U ∧ z.2 ∈ A n z.1})
    (cov : ∀ x ∈ U, ∀ s, Gen s → ∃ m, ∀ n ≥ m, A n (s • x) = shift s '' A n x)
    (inc : ∀ x ∈ U, pole ∈ P x → ∃ m, ∀ n ≥ m, pole ∈ A n x) :
    HyperfiniteOn (Orbit Γ) U := by
  refine finite_ray_criterion_on act U mbU inv (fun n => mask U (A n)) ⟨?_,mb,?_,?_⟩
  · intro n x
    by_cases hx : x ∈ U
    · rw [mask_in hx]
      exact fin n x hx
    · rw [mask_out hx]
      exact finite_empty
  · intro s hs x hx
    obtain ⟨m,t⟩ := cov x hx s hs
    refine ⟨m,fun n hn => ?_⟩
    rw [mask_in (inv s x hx),mask_in hx,t n hn]
  · intro x hx e
    obtain ⟨m,t⟩ := inc x hx e
    exact ⟨m,fun n hn => ⟨hx,t n hn⟩⟩

theorem layers_on (act : BorelAction Γ X)
    (U : Set X) (mbU : MeasurableSet U) (inv : ∀ (g : Γ) x, x ∈ U → g • x ∈ U)
    (h : ScatteredCover U) : HyperfiniteOn (Orbit Γ) U := by
  obtain ⟨A,t⟩ := cover_selection U inv h
  exact finite_ray_criterion_on act U mbU inv A t

theorem scattered_on (act : BorelAction Γ X)
    (U : Set X) (mbU : MeasurableSet U) (inv : ∀ (g : Γ) x, x ∈ U → g • x ∈ U)
    (h : ∀ x ∈ U, Scattered (paths x ∩ singular)) : HyperfiniteOn (Orbit Γ) U :=
  layers_on act U mbU inv (one_layer act U mbU h)

theorem countable_paths_on (act : BorelAction Γ X)
    (U : Set X) (mbU : MeasurableSet U) (inv : ∀ (g : Γ) x, x ∈ U → g • x ∈ U)
    (h : ∀ x ∈ U, (paths x).Countable) : HyperfiniteOn (Orbit Γ) U :=
  scattered_on act U mbU inv fun x hx => paths_countable_suffices x (h x hx)

theorem cover_hyperfinite (act : BorelAction Γ X) (h : ScatteredCover (univ : Set X)) :
    Hyperfinite (Orbit Γ : X → X → Prop) := by
  obtain ⟨A,t⟩ := cover_selection univ (fun _ _ _ => mem_univ _) h
  exact finite_ray_criterion act A t.finite t.borel
    (fun x s hs => t.covariance s hs x (mem_univ x))
    (fun x => t.coverage x (mem_univ x))

/-- The layers need be equivariant only for the four specified generators. -/
theorem scattered_layers (act : BorelAction Γ X)
    (R : ℕ → X → Set Sing) (mb : ∀ j, MeasurableSet {z : X × Sing | z.2 ∈ R j z.1})
    (cov : ∀ j s, Gen s → ∀ x, R j (s • x) = shift s '' R j x)
    (sc : ∀ j x, ScatteredSing (R j x)) (incl : ∀ x, P x ⊆ ⋃ j, R j x) :
    Hyperfinite (Orbit Γ : X → X → Prop) := by
  refine cover_hyperfinite act ⟨R,?_,fun j s hs x _ => cov j s hs x,
    fun j x _ => sc j x, fun x _ => incl x⟩
  intro i
  simpa only [mem_univ,true_and] using mb i

theorem scattered_singular_rays (act : BorelAction Γ X)
    (h : ∀ x : X, Scattered (paths x ∩ singular)) :
    Hyperfinite (Orbit Γ : X → X → Prop) :=
  cover_hyperfinite act (one_layer act univ MeasurableSet.univ (fun x _ => h x))

theorem countable_paths (act : BorelAction Γ X) (h : ∀ x : X, (paths x).Countable) :
    Hyperfinite (Orbit Γ : X → X → Prop) :=
  scattered_singular_rays act (fun x => paths_countable_suffices x (h x))

end G53
