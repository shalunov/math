import SingleRowsCorollaries

namespace SingleRows
open FirstOrder Filter MeasureTheory ProbabilityTheory
open scoped Classical
noncomputable section

variable {L : Language.{0,0}} [∀ k, Countable (L.Functions k)]
  [∀ k, Countable (L.Relations k)] {M : Rows → L.Structure ℕ}
  (h : Measurable (tables L ∘ M)) (a : Set ℕ)

local notation "μ" => Measure.infinitePi (fun _ : ℕ => Measure.infinitePi
  (fun _ : ℕ => bernoulliMeasure true false ⟨1/2, by constructor <;> norm_num⟩))

include h in
theorem category_bits_mask (ls : BorelStep .category .bits a)
    (inv : ∀ x y : Rows, (∀ i, {j | x i j ≠ y i j}.Finite) → Nonempty (Iso (M x) (M y))) :
    (∀ᶠ p in residual (Rows × Rows), Nonempty (Iso (M p.1) (M (splice a p)))) ↔
      ∀ i ∈ a, ∀ᶠ p in residual (Rows × Rows), Nonempty (Iso (M p.1) (M (splice {i} p))) :=
  single_rows ls h inv

include h in
theorem probability_bits_mask (ls : BorelStep .probability .bits a)
    (inv : ∀ x y : Rows, (∀ i, {j | x i j ≠ y i j}.Finite) → Nonempty (Iso (M x) (M y))) :
    (∀ᵐ p ∂Measure.prod μ μ, Nonempty (Iso (M p.1) (M (splice a p)))) ↔
      ∀ i ∈ a, ∀ᵐ p ∂Measure.prod μ μ, Nonempty (Iso (M p.1) (M (splice {i} p))) :=
  single_rows ls h inv

include h in
theorem category_perm_mask (ls : BorelStep .category .perm a)
    (inv : ∀ (σ : ℕ ≃ ℕ) (x : Rows), Nonempty (Iso (M x) (M (fun i => x (σ i))))) :
    (∀ᶠ p in residual (Rows × Rows), Nonempty (Iso (M p.1) (M (splice a p)))) ↔
      ∀ i ∈ a, ∀ᶠ p in residual (Rows × Rows), Nonempty (Iso (M p.1) (M (splice {i} p))) :=
  single_rows ls h inv

include h in
theorem probability_perm_mask (ls : BorelStep .probability .perm a)
    (inv : ∀ (σ : ℕ ≃ ℕ) (x : Rows), Nonempty (Iso (M x) (M (fun i => x (σ i))))) :
    (∀ᵐ p ∂Measure.prod μ μ, Nonempty (Iso (M p.1) (M (splice a p)))) ↔
      ∀ i ∈ a, ∀ᵐ p ∂Measure.prod μ μ, Nonempty (Iso (M p.1) (M (splice {i} p))) :=
  single_rows ls h inv

theorem category_perm_literal (ls : BorelStep .category .perm Set.univ)
    (f : Rows → (Σ n : ℕ, ℕ × (Fin n → ℕ)) → Bool) (hf : Measurable f)
    (inv : ∀ (σ : ℕ ≃ ℕ) (x : Rows), ∃ e : ℕ ≃ ℕ, ∀ n i (u : Fin n → ℕ),
      f x ⟨n,i,u⟩ = f (x ∘ σ) ⟨n,i,e ∘ u⟩)
    (one : ∀ i : ℕ, ∀ᶠ p in residual (Rows × Rows), ∃ e : ℕ ≃ ℕ, ∀ n j (u : Fin n → ℕ),
      f p.1 ⟨n,j,u⟩ = f (fun k => if k ∈ ({i} : Set ℕ) then p.2 k else p.1 k) ⟨n,j,e ∘ u⟩) :
    ∃ x₀ : Rows, ∀ᶠ x in residual Rows, ∃ e : ℕ ≃ ℕ, ∀ n i (u : Fin n → ℕ),
      f x ⟨n,i,u⟩ = f x₀ ⟨n,i,e ∘ u⟩ :=
  category_perm ls hf inv (fun i => by
    have e : ∀ p : Rows × Rows, splice {i} p =
        fun k => if k ∈ ({i} : Set ℕ) then p.2 k else p.1 k := by
      intro p
      funext k
      by_cases b : k = i <;> simp [splice,b]
    simp only [e]
    exact one i)

end
end SingleRows
