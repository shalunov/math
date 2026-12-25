import Matching
import Elementary
import Codes

namespace IU.Ch5.Reference
variable {M I J : Type} {T : Theory M I} (A : Reference T J)

abbrev Input := ∀ j, Component T (A.lab j)

/-- A label-preserving matching of classes, with their multiplicities. -/
def Matches (p q : A.Input) : Prop :=
  ∃ e : J ≃ J, (∀ j, A.lab j = A.lab (e j)) ∧ ∀ j, LocIso (p j) (q (e j))

/-- Fixed remainder, all the named relations, the tags and the precise classes
in the elementary copy. The representatives need not themselves be retained. -/
def Exact (p : A.Input) (y : Models T A.Domain) : Prop :=
  ∃ f : J → ℕ → M, (∀ j, ClassModel T (A.c j) (f j) ∧ diagram T (f j) = (p j).val) ∧
    diagram T (A.join f) = y.val ∧ (∀ u, T.tag (A.join f u) = (A.block u).map A.lab) ∧
    (∀ u j, T.E (A.join f u) (A.join f (A.point j 0)) ↔ A.block u = some j) ∧
    (∀ b : A.rest, A.join f (.inl b) = b.val)

private theorem measurable_join (f : A.Input → J → ℕ → M)
    (hf : ∀ p j, ClassModel T (A.c j) (f p j) ∧ diagram T (f p j) = (p j).val) :
    Measurable (fun p => diagram T (A.join (f p))) := by
  refine Measurable.of_eval fun n => Measurable.of_eval fun Q => Measurable.of_eval fun x => ?_
  rw [← measurableSet_setOfPred]
  refine T.boxes A.lab (fun _ : A.Input => A.c) (fun _ => A.mark)
    (fun p => MeasurableSet {ω | p ω}) (fun _ _ h k => h.inter k)
    (fun n p h => by rw [Set.ofPred_exists]; exact MeasurableSet.iUnion h)
    Q.val Q.property (fun p => A.join (f p) ∘ x) (A.block ∘ x)
    (fun p a => A.inside (f p) (fun j => (hf p j).1) (x a)) ?_
  intro β _ R hR r j ht
  cases j with
  | none =>
    choose b hb using fun a => A.cases_rest (u := x (r a)) (ht a)
    have eq (p : A.Input) : (A.join (f p) ∘ x) ∘ r = fun a => (b a).val := by
      funext a
      simp only [Function.comp_apply, hb]
      rfl
    simp only [eq]
    exact measurableSet_setOfPred.mpr measurable_const
  | some j =>
    choose k hk using fun a => A.cases_block (u := x (r a)) (j := j) (ht a)
    have eq (p : A.Input) : (A.join (f p) ∘ x) ∘ r = f p j ∘ k := by
      funext a
      simp only [Function.comp_apply, hk]
      rfl
    simp only [eq]
    exact measurable_local (fun p : A.Input => p j) (measurable_pi_apply j)
      (fun p => f p j) (fun p => (hf p j).2) hR k

/-- Replacing classes, first two assertions of Theorem 5.1.1. -/
theorem replace (rich : Rich T) :
    ∃ F : A.Input → Models T A.Domain, Measurable F ∧
      (∀ p, A.Exact p (F p)) ∧ ∀ p q, Isomorphic (F p) (F q) ↔ A.Matches p q := by
  classical
  choose f hf using fun (p : A.Input) (j : J) => realize_component rich (A.mark j) (p j)
  have models (p : A.Input) := fun j => (hf p j).1
  let F (p : A.Input) : Models T A.Domain :=
    ⟨diagram T (A.join (f p)), A.join (f p), A.injective_join (models p),
      A.elementary_join (f p) (models p), rfl⟩
  refine ⟨F,(A.measurable_join f hf).subtype_mk,fun p =>
    ⟨f p,hf p,rfl,A.type_of (models p),A.on_block (models p),fun _ => rfl⟩,?_⟩
  intro p q
  have loc (j k : J) : LocIso (p j) (q k) ↔ Iso T (f p j) (f q k) := by
    unfold LocIso
    rw [← (hf p j).2, ← (hf q k).2]
    exact iso_diagram _ _
  change CodeIso (T := T) (diagram T (A.join (f p))) (diagram T (A.join (f q))) ↔ _
  rw [iso_diagram]
  constructor
  · intro h
    obtain ⟨e,he,hj⟩ := A.read_match (models p) (models q) h
    exact ⟨e,he,fun j => (loc j (e j)).mpr (hj j)⟩
  · rintro ⟨e,he,hj⟩
    exact A.lift_match (models p) (models q) e he (fun j => (loc _ _).mp (hj j))

end IU.Ch5.Reference

#print axioms IU.Ch5.Reference.replace
