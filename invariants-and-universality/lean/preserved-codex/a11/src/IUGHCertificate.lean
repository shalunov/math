import IUGHChains

/-! A common analytic test for failures of the ASI and cardinality
certificates. Coverage is required only on the specified vertex set. -/
open Set MeasureTheory GH
namespace IUA11
variable {X T I : Type}

theorem large_nat (P : X → Prop) : ¬ Large ℕ P ↔ {x | P x}.Finite := by
  constructor
  · intro hn
    by_contra hi
    let e := Set.Infinite.natEmbedding _ hi
    exact hn ⟨fun n => e n, Subtype.val_injective.comp e.injective,fun n => (e n).property⟩
  · rintro h ⟨f,hf,m⟩
    exact Set.infinite_of_injective_forall_mem (s := {x | P x}) hf m h

variable [MeasurableSpace X] [StandardBorelSpace X]

def Pass (G : SimpleGraph X) (B : Set X) (r : ℕ) (J : Type) (s : I → Code) : Prop :=
  (∀ i, Valid (s i)) ∧ (∀ x ∈ B, ∃ i, x ∈ read X (s i)) ∧
  ∀ i v, ¬ Large J (F G r (read X (s i)) v)

variable [MeasurableSpace T] [StandardBorelSpace T]

theorem failPass [Countable I] (J : Type) [Countable J]
    {H : T → SimpleGraph X} {B : T → Set X} {s : T → I → Code}
    (had : AP (fun p : T × X × X => (H p.1).Adj p.2.1 p.2.2))
    (hb : AP (fun p : T × X => p.2 ∈ B p.1))
    (hs : Measurable s) (r : ℕ) :
    AP (fun t => ¬Pass (H t) (B t) r J (s t)) := by
  have inv : AP (fun t => ∃ i, ¬ Valid (s t i)) :=
    AP.some fun i => AP.invalid (hs.eval (a := i))
  have miss : AP (fun t => ∃ x ∈ B t, ∀ i, Eval X (s t i) x false) :=
    AP.ex (hb.and (AP.all fun i => AP.evaluation X
      ((hs.eval (a := i)).comp measurable_fst) measurable_snd false))
  have big : AP (fun t => ∃ i v, Large J (F (H t) r (read X (s t i)) v)) :=
    AP.some fun i => AP.bigChain (S := fun t => read X (s t i)) had
      (AP.evaluation X ((hs.eval (a := i)).comp measurable_fst) measurable_snd true) J r
  refine (inv.or (miss.or big)).congr ?_
  intro t
  by_cases hv : ∀ i, Valid (s t i)
  · rw [Pass,and_iff_right hv,not_and_or]
    simp only [hv,eval_false (hv _),not_true_eq_false,exists_false,false_or,not_forall,not_exists,exists_prop,not_not]
  · have he := not_forall.mp hv
    simp [Pass,hv,he]

end IUA11
