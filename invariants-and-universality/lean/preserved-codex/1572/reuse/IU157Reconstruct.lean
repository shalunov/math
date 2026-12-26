module

public import IU157Companion
public import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.Ultraproducts
import Mathlib.Order.Filter.AtTopBot.Basic

/-! Corollary 15.7.2, p. 305. Reconstruct the companion property from
the agreement of universal consequences and existential equivalents.
This is the first-order argument once both conditions are available. -/

@[expose] public section
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Filter
open scoped Classical
universe u

namespace IU.Root.Ch17.JointGroups
noncomputable section

variable {L : Language.{u,u}} {T S : L.Theory}

/-- Agreement on the universal closures of quantifier-free formulas. -/
def UniversalConsequencesAgree (T S : L.Theory) : Prop :=
  ∀ (n : ℕ) (φ : L.Formula (Fin n)), φ.IsQF → (T ⊨ᵇ φ ↔ S ⊨ᵇ φ)

def HasExistentialEquivalents (S : L.Theory) : Prop :=
  ∀ (n : ℕ) (φ : L.Formula (Fin n)), ∃ ψ : L.Formula (Fin n),
    ψ.IsExistential ∧ ∀ (M : IUModel S) (v : Fin n → M), φ.Realize v ↔ ψ.Realize v

private theorem restrict_qf {α β : Type*} [DecidableEq α] {n : ℕ}
    {φ : L.BoundedFormula α n} (h : φ.IsQF) (f : φ.freeVarFinset → β) :
    (φ.restrictFreeVar f).IsQF := by
  induction h with
  | falsum => exact .falsum
  | of_isAtomic ha =>
    cases ha with
    | equal => exact .of_isAtomic (.equal _ _)
    | rel => exact .of_isAtomic (.rel _ _)
  | imp _ _ ih₁ ih₂ => exact .imp (ih₁ _) (ih₂ _)

/-- Use the finitely many variables actually occurring in the formula.
Failure to realize it would give a universal consequence in just one theory. -/
private theorem qf_witness (h : UniversalConsequencesAgree T S) (M : IUModel T)
    (φ : L.Formula M) (hq : φ.IsQF) (ht : φ.Realize (id : M → M)) :
    ∃ N : IUModel S, ∃ a : M → N, φ.Realize a := by
  let e := Fintype.equivFin φ.freeVarFinset
  let ψ : L.Formula (Fin (Fintype.card φ.freeVarFinset)) := φ.restrictFreeVar e
  have hψ : ψ.IsQF := restrict_qf hq e
  by_contra hn
  have hs : S ⊨ᵇ ψ.not := by
    apply Theory.models_formula_iff.mpr
    intro N v
    apply Formula.realize_not.mpr
    intro hv
    let a (x : M) := if hx : x ∈ φ.freeVarFinset then v (e ⟨x,hx⟩) else Classical.arbitrary N
    have he (x : φ.freeVarFinset) : v (e x) = a x := by
      simp only [a, dite_eq_left x.property]
    exact hn ⟨N, a, (BoundedFormula.realize_restrictFreeVar
      (φ := φ) (f := e) (v := v) (xs := default) a he).mp hv⟩
  let w (i : Fin (Fintype.card φ.freeVarFinset)) : M := (e.symm i).val
  have htw := Theory.models_formula_iff.mp ((h _ ψ.not hψ.not).mpr hs) M w
  apply Formula.realize_not.mp htw
  exact (BoundedFormula.realize_restrictFreeVar (φ := φ) (f := e)
    (v := w) (xs := default) id (fun x => by simp [w])).mpr ht

private abbrev TrueQF (M : IUModel T) :=
  {φ : L.Formula M // φ.IsQF ∧ φ.Realize (id : M → M)}

private theorem conjoin (S : L.Theory) (M : IUModel T) (s : Finset (TrueQF M)) :
    ∃ φ : TrueQF M, ∀ (N : IUModel S) (v : M → N), φ.val.Realize v →
      ∀ ψ ∈ s, ψ.val.Realize v := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨⟨⊤, .top, Formula.realize_top.mpr trivial⟩, fun _ _ _ _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert ψ s _ ih =>
    obtain ⟨φ, hφ⟩ := ih
    refine ⟨⟨ψ.val ⊓ φ.val, ψ.property.1.inf φ.property.1,
      Formula.realize_inf.mpr ⟨ψ.property.2, φ.property.2⟩⟩, ?_⟩
    intro N v hv χ hχ
    obtain ⟨hψ, h⟩ := Formula.realize_inf.mp hv
    rcases Finset.mem_insert.mp hχ with rfl | hχ
    · exact hψ
    · exact hφ N v h χ hχ

private theorem partial_diagram (h : UniversalConsequencesAgree T S) (M : IUModel T)
    (s : Finset (TrueQF M)) :
    ∃ N : IUModel S, ∃ v : M → N, ∀ ψ ∈ s, ψ.val.Realize v := by
  obtain ⟨φ, hall⟩ := conjoin S M s
  obtain ⟨N, v, hv⟩ := qf_witness h M φ.val φ.property.1 φ.property.2
  exact ⟨N, v, hall N v hv⟩

private theorem diagram_embedding {M N : Type u} [L.Structure M] [L.Structure N]
    (w : M → N) (agree : ∀ φ : L.Formula M, φ.IsQF →
      (φ.Realize w ↔ φ.Realize (id : M → M))) : Nonempty (M ↪[L] N) := by
  refine ⟨{ toFun := w, inj' := ?_, map_fun' := ?_, map_rel' := ?_ }⟩
  · intro x y hxy
    exact (agree ((Term.var x).equal (Term.var y)) (.of_isAtomic (.equal _ _))).mp hxy
  · intro n f x
    exact (agree ((Term.var (funMap f x)).equal (Term.func f (Term.var ∘ x)))
      (.of_isAtomic (.equal _ _))).mpr rfl
  · intro n R x
    exact agree (R.formula (Term.var ∘ x)) (.of_isAtomic (.rel _ _))

/-- Realize the quantifier-free diagram by taking an ultraproduct of
models of S over its finite fragments. -/
theorem UniversalConsequencesAgree.extend (h : UniversalConsequencesAgree T S)
    (M : IUModel T) : ∃ N : IUModel S, Nonempty (M ↪[L] N) := by
  choose A v hv using partial_diagram h M
  let I := Finset (TrueQF M)
  let D := Ultrafilter.of (atTop : Filter I)
  let X (i : I) := (A i).Carrier
  let N := (D : Filter I).Product X
  have hN : N ⊨ S := by
    refine ⟨fun φ hφ => ?_⟩
    exact (Ultraproduct.sentence_realize (M := X) (u := D) φ).mpr
      (Eventually.of_forall fun _ => Theory.realize_sentence_of_mem S hφ)
  let w (x : M) : N := ((fun i : I => v i x) : (D : Filter I).Product X)
  have hw (φ : TrueQF M) : φ.val.Realize w := by
    apply (Ultraproduct.realize_formula_cast (M := X) (u := D) φ.val
      (fun x i => v i x)).mpr
    apply Eventually.filter_mono (Ultrafilter.of_le _)
    exact (eventually_ge_atTop ({φ} : Finset (TrueQF M))).mono fun i hi =>
      hv i φ (Finset.singleton_subset_iff.mp hi)
  refine ⟨Theory.ModelType.of S N, diagram_embedding w ?_⟩
  intro φ hφ
  refine ⟨fun hwφ => ?_, fun hφ' => hw ⟨φ, hφ, hφ'⟩⟩
  by_contra hn
  exact Formula.realize_not.mp (hw ⟨φ.not, hφ.not, Formula.realize_not.mpr hn⟩) hwφ

private theorem universal_of_extension
    (h : ∀ M : IUModel T, ∃ N : IUModel S, Nonempty (M ↪[L] N))
    {n : ℕ} {φ : L.Formula (Fin n)} (hφ : φ.IsQF) (hS : S ⊨ᵇ φ) : T ⊨ᵇ φ := by
  apply Theory.models_formula_iff.mpr
  intro M v
  obtain ⟨N, ⟨e⟩⟩ := h M
  exact (hφ.realize_embedding e (v := v) (xs := default)).mp (by
    rw [Unique.eq_default (e ∘ default)]
    exact Theory.models_formula_iff.mp hS N (e ∘ v))

theorem SemanticModelCompanion.universalConsequences (h : SemanticModelCompanion T S) :
    UniversalConsequencesAgree T S :=
  fun _ _ hφ => ⟨universal_of_extension h.back hφ, universal_of_extension h.extend hφ⟩

private theorem exists_forward (he : HasExistentialEquivalents S)
    (M N : IUModel S) (e : M ↪[L] N) {n : ℕ} (φ : L.Formula (Fin n)) (v : Fin n → M)
    (hv : φ.Realize v) : φ.Realize (e ∘ v) := by
  obtain ⟨ψ, hψ, hiff⟩ := he n φ
  apply (hiff N (e ∘ v)).mpr
  have h := hψ.realize_embedding e (v := v) (xs := default) ((hiff M v).mp hv)
  rw [Unique.eq_default (e ∘ default)] at h
  exact h

/-- The companion conditions used in Corollary 15.7.2. Apply existential
preservation both to each formula and to its negation. -/
theorem reconstruct_companion (h : UniversalConsequencesAgree T S)
    (he : HasExistentialEquivalents S) : SemanticModelCompanion T S := by
  have h' : UniversalConsequencesAgree S T := fun n φ hφ => (h n φ hφ).symm
  refine ⟨h.extend, h'.extend, fun M N e => ⟨⟨e, ?_⟩, rfl⟩⟩
  intro n φ v
  refine ⟨fun hN => ?_, exists_forward he M N e φ v⟩
  by_contra hn
  exact Formula.realize_not.mp (exists_forward he M N e φ.not v (Formula.realize_not.mpr hn)) hN

#print axioms UniversalConsequencesAgree.extend
#print axioms SemanticModelCompanion.universalConsequences
#print axioms reconstruct_companion

end
end IU.Root.Ch17.JointGroups
