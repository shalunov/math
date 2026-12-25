import ReplacingClasses

/-! Countable models on ℕ with the σ-algebra of finite formula evaluations. -/
open FirstOrder
open scoped FirstOrder
namespace IU.Ch5
variable {L : Language.{0,0}}

structure NatModel (T : L.Theory) where
  str : L.Structure ℕ
  models : @Language.Theory.Model L ℕ str T

variable {T T' : L.Theory}

def NatModel.truth (a : NatModel T) (n : ℕ) (φ : L.Formula (Fin n)) (x : Fin n → ℕ) :=
  letI := a.str
  φ.Realize x

instance : MeasurableSpace (NatModel T) :=
  MeasurableSpace.comap NatModel.truth inferInstance

def NatIso (a b : NatModel T) : Prop :=
  Nonempty (@Language.Equiv L ℕ ℕ a.str b.str)

theorem equiv_iff_truth (L : Language.{0,0}) (M N : Type) [L.Structure M] [L.Structure N] :
    Nonempty (M ≃[L] N) ↔ ∃ d : M ≃ N, ∀ n (φ : L.Formula (Fin n)) (x : Fin n → M),
      φ.Realize x ↔ φ.Realize (d ∘ x) := by
  constructor
  · rintro ⟨d⟩
    exact ⟨d.toEquiv, fun _ φ x => (d.toElementaryEmbedding.map_formula φ x).symm⟩
  · rintro ⟨d,h⟩
    let g : M ↪ₑ[L] N := ⟨d,fun {n} φ x => (h n φ x).symm⟩
    exact ⟨⟨d,fun {_} F x => g.map_fun F x,fun {_} R x => g.map_rel R x⟩⟩

theorem natural_iso (a b : NatModel T) :
    NatIso a b ↔ ∃ d : ℕ ≃ ℕ, ∀ n φ x, a.truth n φ x ↔ b.truth n φ (d ∘ x) :=
  @equiv_iff_truth L ℕ ℕ a.str b.str

theorem measurable_truth (T : L.Theory) (n : ℕ) (φ : L.Formula (Fin n)) (x : Fin n → ℕ) :
    Measurable (fun a : NatModel T => a.truth n φ x) := by
  have h : Measurable (@NatModel.truth L T) := Measurable.of_comap_le le_rfl
  have hn := (measurable_pi_apply n).comp h
  have hp := (measurable_pi_apply φ).comp hn
  exact (measurable_pi_apply x).comp hp

theorem measurable_models {X : Type} [MeasurableSpace X] {F : X → NatModel T}
    (h : ∀ n φ x, Measurable fun a => (F a).truth n φ x) : Measurable F := by
  have h' : Measurable (NatModel.truth ∘ F) :=
    Measurable.of_eval fun n => Measurable.of_eval fun φ =>
      Measurable.of_eval fun x => h n φ x
  exact (measurable_iff_comap_le).mpr (by unfold instMeasurableSpaceNatModel; rw [MeasurableSpace.comap_comp]; exact h'.comap_le)

theorem include_models (h : T ⊆ T') :
    ∃ F : NatModel T' → NatModel T, Measurable F ∧
      ∀ a b, NatIso a b ↔ NatIso (F a) (F b) := by
  let F (a : NatModel T') : NatModel T := ⟨a.str,by
    let := a.str
    have ha : ℕ ⊨ T' := a.models
    exact T.model_iff.mpr fun _ hx => T'.realize_sentence_of_mem (h hx)⟩
  exact ⟨F,measurable_models (fun n φ x => measurable_truth T' n φ x),fun _ _ => Iff.rfl⟩

end IU.Ch5
#print axioms IU.Ch5.natural_iso
#print axioms IU.Ch5.include_models
