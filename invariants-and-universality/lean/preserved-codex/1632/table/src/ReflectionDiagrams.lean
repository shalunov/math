import Mathlib.ModelTheory.Satisfiability

/-!
Proposition 16.3.2, common elementary extension.
Source/Boundary-of-Universality.tex, lines 3219–3222.
-/

namespace IU1632

open FirstOrder FirstOrder.Language Cardinal

universe u

variable {L : Language.{u,u}} {T : L.Theory}

/-- A finite part of an elementary diagram can be interpreted in any other
nonempty model of the same complete theory. Close the conjunction existentially. -/
private theorem realizeFragment (hT : T.IsComplete)
    (A N : Type u) [L.Structure A] [L.Structure N] [Nonempty A] [Nonempty N]
    [A ⊨ T] [N ⊨ T] (s : Finset {φ : L.Formula A // φ.Realize id}) :
    ∃ v : A → N, ∀ x ∈ s, x.val.Realize v := by
  classical
  let ψ : L.Formula A := Formula.iInf (fun x : s => x.val.val)
  have hA : ψ.exClosure.Realize A := by
    apply Formula.exists_realize_equivSentence_iff_realize_exClosure.mp
    refine ⟨id, ?_⟩
    let := constantsOn.structure (id : A → A)
    exact (Formula.realize_equivSentence A ψ).mpr
      (Formula.realize_iInf.mpr fun x => x.val.property)
  have hN := (elementarilyEquivalent_iff.mp (hT.models_elementarily_equivalent A N)
    ψ.exClosure).mp hA
  obtain ⟨v, hv⟩ := Formula.exists_realize_equivSentence_iff_realize_exClosure.mpr hN
  let := constantsOn.structure v
  have hψ : ψ.Realize v := (Formula.realize_equivSentence N ψ).mp hv
  exact ⟨v, fun x hx => Formula.realize_iInf.mp hψ ⟨x, hx⟩⟩

/-- The disjoint copies of all elementary diagrams have a common model.
The constants for the i-th model have names (i, a). Compactness is applied
as the directed union of theories with finite fragments in each copy. -/
private theorem diagrams (hT : T.IsComplete) {I : Type u}
    (M : I → Type u) [∀ i, L.Structure (M i)] [∀ i, Nonempty (M i)]
    [∀ i, (M i) ⊨ T] :
    ∃ D : L[[Σ i, M i]].Theory, D.IsSatisfiable ∧
      (L.lhomWithConstants (Σ i, M i)).onTheory T ⊆ D ∧
      ∀ (i : I) (φ : L.Formula (M i)), φ.Realize id →
        Formula.equivSentence (φ.relabel (Sigma.mk i : M i → Σ j, M j)) ∈ D := by
  classical
  let F := fun i => {φ : L.Formula (M i) // φ.Realize id}
  let P := ∀ i, Finset (F i)
  let name (i : I) (x : F i) : L[[Σ j, M j]].Sentence :=
    Formula.equivSentence (x.val.relabel (Sigma.mk i))
  let D (s : P) : L[[Σ i, M i]].Theory :=
    (L.lhomWithConstants (Σ i, M i)).onTheory T ∪ {ψ | ∃ i, ∃ x ∈ s i, name i x = ψ}
  have mono : Monotone D := by
    intro s t h
    apply Set.union_subset_union_right
    rintro ψ ⟨i, x, hx, rfl⟩
    exact ⟨i, x, h i hx, rfl⟩
  refine ⟨⋃ s, D s, ?_, Set.Subset.trans Set.subset_union_left
    (Set.subset_iUnion D (fun _ => ∅)), ?_⟩
  · apply (Theory.isSatisfiable_directed_union_iff mono.directed_le).mpr
    intro s
    let N := hT.1.some
    choose v hv using fun i => realizeFragment hT (M i) N (s i)
    let := constantsOn.structure (fun x : Σ i, M i => v x.1 x.2)
    have : N ⊨ D s := by
      apply Theory.Model.union ((LHom.onTheory_model _ _).2 inferInstance)
      constructor
      rintro ψ ⟨i, x, hx, rfl⟩
      exact (Formula.realize_equivSentence N _).mpr (Formula.realize_relabel.mpr (hv i x hx))
    exact Theory.Model.isSatisfiable N
  · intro i φ hφ
    let x : F i := ⟨φ, hφ⟩
    refine Set.mem_iUnion.mpr ⟨Function.update (fun j => (∅ : Finset (F j))) i {x},
      Or.inr ⟨i, x, ?_, rfl⟩⟩
    simp

/-- Common elementary extension up to embeddings, with the size bound of
Proposition 16.3.2. Apply downward Löwenheim–Skolem in the language with
all constants so that each diagram is preserved in the smaller model. -/
theorem commonExtension {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hL : L.card ≤ κ)
    (hT : T.IsComplete) {I : Type u} (hI : #I ≤ κ) (M : I → Type u)
    [∀ i, L.Structure (M i)] [∀ i, Nonempty (M i)] [∀ i, (M i) ⊨ T]
    (hM : ∀ i, #(M i) ≤ κ) :
    ∃ (N : Type u) (_ : L.Structure N), Nonempty N ∧ (N ⊨ T) ∧ #N ≤ κ ∧
      ∀ i, Nonempty (M i ↪ₑ[L] N) := by
  have hcard : #(Σ i, M i) ≤ κ := by
    rw [mk_sigma]
    exact (sum_le_mk_mul_iSup _).trans ((mul_le_mul' hI (ciSup_le' hM)).trans_eq (mul_eq_self hκ))
  have hc : L[[Σ i, M i]].card ≤ κ := by
    rw [card_withConstants, lift_id, lift_id]
    exact (add_le_add hL hcard).trans_eq (add_eq_self hκ)
  obtain ⟨D, ⟨A⟩, hDT, hD⟩ := diagrams hT M
  have small : ∃ N : D.ModelType, #N ≤ κ := by
    rcases le_total #A κ with h | h
    · exact ⟨A, h⟩
    obtain ⟨N, ⟨e⟩, he⟩ := L[[Σ i, M i]].exists_elementaryEmbedding_card_eq_of_le A κ
      hκ (by simpa using hc) (by simpa using h)
    have : Nonempty N := e.elementarilyEquivalent.symm.nonempty
    have : N ⊨ D := (e.theory_model_iff D).mpr A.is_model
    exact ⟨Theory.ModelType.of D N, he.le⟩
  obtain ⟨N, hN⟩ := small
  let := (L.lhomWithConstants (Σ i, M i)).reduct N
  have ht : N ⊨ T := (LHom.onTheory_model _ _).mp (N.is_model.mono hDT)
  refine ⟨N, inferInstance, inferInstance, ht, hN, ?_⟩
  intro i
  let f : M i → N := fun a => (L.con (Sigma.mk i a : Σ j, M j) : N)
  have preserve (φ : L.Formula (M i)) (hφ : φ.Realize id) : φ.Realize f := by
    have hn : N ⊨ Formula.equivSentence (φ.relabel (Sigma.mk i : M i → Σ j, M j)) :=
      D.realize_sentence_of_mem (hD i φ hφ)
    exact Formula.realize_relabel.mp ((Formula.realize_equivSentence N _).mp hn)
  refine ⟨⟨f, ?_⟩⟩
  intro n φ x
  have iff_realize (ψ : L.Formula (M i)) : ψ.Realize f ↔ ψ.Realize id := by
    refine ⟨fun h => ?_, preserve ψ⟩
    by_contra hf
    exact Formula.realize_not.mp (preserve ψ.not (Formula.realize_not.mpr hf)) h
  simpa only [Formula.realize_relabel, Function.id_comp] using iff_realize (φ.relabel x)

#print axioms commonExtension

end IU1632
