import IUPrinted15121ActualAtomlessSourceExtendsOccupiedPatterns
import Mathlib.Data.Fintype.Powerset

open Set FirstOrder

namespace InvariantsUniversality.ResidualDetector

universe u v
noncomputable section

variable {σ : Signature.{v}} {A : Type u} [AlgebraOf σ A] [Finite A]
variable {B C : Type u} [BooleanAlgebra B] [BooleanAlgebra C]

theorem actual_atomless_powers_match_formulas {n : ℕ}
    (hB : ∀ b : B, ¬ IsAtom b) (hC : ∀ c : C, ¬ IsAtom c)
    (φ : σ.actualFirstOrderLanguage.Formula (Fin n))
    (a : Fin n → BooleanPower B A) (b : Fin n → BooleanPower C A)
    (h : occupiedTuplePatterns a = occupiedTuplePatterns b) :
    φ.Realize a ↔ φ.Realize b := by
  change FirstOrder.Language.BoundedFormula.Realize φ a Fin.elim0 ↔
    FirstOrder.Language.BoundedFormula.Realize φ b Fin.elim0
  let s : Fin n ⊕ Fin 0 → Fin n := Sum.elim id Fin.elim0
  have hRead {D : Type u} [BooleanAlgebra D] (x : Fin n → BooleanPower D A) :
      occupiedTuplePatterns (Sum.elim x (Fin.elim0 : Fin 0 → BooleanPower D A)) =
        ((fun r : Fin n → A => r ∘ s) '' occupiedTuplePatterns x) := by
    ext z
    constructor
    · rintro ⟨p,rfl⟩
      refine ⟨fun i => x i p,Set.mem_range_self p,?_⟩
      funext i
      cases i with
      | inl i => rfl
      | inr i => exact Fin.elim0 i
    · rintro ⟨_,⟨p,rfl⟩,rfl⟩
      refine ⟨p,?_⟩
      funext i
      cases i with
      | inl i => rfl
      | inr i => exact Fin.elim0 i
  exact actual_bounded_formula_realize_of_same_occupied
    (actualAtomlessSource_extendsOccupiedPatterns hB)
    (actualAtomlessSource_extendsOccupiedPatterns hC) φ a b Fin.elim0 Fin.elim0
    ((hRead a).trans ((congrArg (fun s' : Set (Fin n → A) => ((fun r : Fin n → A => r ∘ s) '' s')) h).trans (hRead b).symm))

/-- The actual induced arrow for atomless Boolean bases is now
elementary with no witness-extension premise. -/
def actual_boolean_power_elementary_of_atomless
    (e : BoundedLatticeHom B C) (he : Function.Injective e)
    (hB : ∀ b : B, ¬ IsAtom b) (hC : ∀ c : C, ¬ IsAtom c) :
    σ.actualFirstOrderLanguage.ElementaryEmbedding (BooleanPower B A) (BooleanPower C A) :=
  actual_boolean_power_elementary_of_pattern_extension e he
    (actualAtomlessSource_extendsOccupiedPatterns hB)
    (actualAtomlessSource_extendsOccupiedPatterns hC)

/-- A finite truth table of actual occupied tuple sets. A pattern not
realized in an actual atomless power is never entered in the table. -/
def actualAtomlessFormulaTruthTable {n : ℕ}
    (φ : σ.actualFirstOrderLanguage.Formula (Fin n)) : Set (Set (Fin n → A)) :=
  {s | ∃ (D : Type u) (di : BooleanAlgebra D),
    let _ : BooleanAlgebra D := di
    Nontrivial D ∧ (∀ b : D, ¬ IsAtom b) ∧
      ∃ a : Fin n → BooleanPower D A, occupiedTuplePatterns a = s ∧ φ.Realize a}

theorem actual_mem_truth_table_iff {n : ℕ} [Nontrivial B]
    (hB : ∀ b : B, ¬ IsAtom b) (φ : σ.actualFirstOrderLanguage.Formula (Fin n))
    (a : Fin n → BooleanPower B A) :
    occupiedTuplePatterns a ∈ actualAtomlessFormulaTruthTable φ ↔ φ.Realize a := by
  constructor
  · rintro ⟨D,di,hD,hAt,b,hMatch,hb⟩
    let _ : BooleanAlgebra D := di
    exact (actual_atomless_powers_match_formulas hAt hB φ b a hMatch).1 hb
  · intro h
    exact ⟨B,inferInstance,inferInstance,hB,a,rfl,h⟩

/-- For every selected fragment (in particular the primitive
existential formulas) pick finitely many original formula
representatives from the fragment itself. Equality of actual truth
tables, not a substitute syntax, proves the equivalences. -/
theorem actual_finite_representatives_modulo_atomless_powers {n : ℕ}
    (P : Set (σ.actualFirstOrderLanguage.Formula (Fin n))) :
    ∃ S : Set (σ.actualFirstOrderLanguage.Formula (Fin n)), S.Finite ∧ S ⊆ P ∧
      ∀ φ ∈ P, ∃ ψ ∈ S, ∀ (D : Type u) [BooleanAlgebra D] [Nontrivial D],
        (∀ b : D, ¬ IsAtom b) → ∀ a : Fin n → BooleanPower D A, φ.Realize a ↔ ψ.Realize a := by
  classical
  let tables := Set.range (fun φ : P => actualAtomlessFormulaTruthTable (A := A) φ.val)
  let pick (s : tables) : P := Classical.choose s.property
  have hPick (s : tables) : actualAtomlessFormulaTruthTable (pick s).val = s.val :=
    Classical.choose_spec s.property
  let S := Set.range (fun s : tables => (pick s).val)
  refine ⟨S,Set.finite_range _,?_,?_⟩
  · rintro _ ⟨s,rfl⟩
    exact (pick s).property
  · intro φ hφ
    let s : tables := ⟨actualAtomlessFormulaTruthTable φ,⟨⟨φ,hφ⟩,rfl⟩⟩
    refine ⟨(pick s).val,⟨s,rfl⟩,?_⟩
    intro D _ _ hD a
    exact (actual_mem_truth_table_iff hD φ a).symm.trans
      (Iff.trans (Iff.of_eq (congrArg (fun T => occupiedTuplePatterns a ∈ T) (hPick s).symm))
        (actual_mem_truth_table_iff hD (pick s).val a))

end
end InvariantsUniversality.ResidualDetector

#print axioms InvariantsUniversality.ResidualDetector.actual_boolean_power_elementary_of_atomless
#print axioms InvariantsUniversality.ResidualDetector.actual_finite_representatives_modulo_atomless_powers
