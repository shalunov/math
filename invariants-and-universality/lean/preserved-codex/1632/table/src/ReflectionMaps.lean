import ReflectionTruth

/-! §16.3.2, lines 3194–3197 and 3214–3216. Take classes of the
images of all ground elements under a named embedding. -/
noncomputable section
namespace IU1632
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Cardinal
universe u
variable {B K : Type u} [CompleteBooleanAlgebra B] {L : Language.{u,u}} {p q : B}

open Classical in
/-- Boolean value of agreement with a ground truth. -/
def agrees (b : B) (P : Prop) : B := if P then b else bᶜ

theorem agrees_iff (U : Ultra B) {b : B} {P : Prop} (h : U.holds (agrees b P)) :
    U.holds b ↔ P := by
  by_cases hp : P
  · rw [agrees, ite_eq_left hp] at h
    exact iff_of_true h hp
  · rw [agrees, ite_eq_right hp, U.neg] at h
    exact iff_of_false h hp

namespace Host
variable (H : Host L p) {M : Type u} [L.Structure M]

/-- Boolean value that e embeds a ground structure, including reflection
of relations and equality. Function symbols include all constants. -/
def embedding (e : M → Index B H.X) : B :=
  (⨅ x, ⨅ y, agrees (H.eqV (e x) (e y)) (x = y)) ⊓
  (⨅ n, ⨅ f : L.Functions n, ⨅ x : Fin n → M,
    H.eqV (e (funMap f x)) (H.op f (e ∘ x))) ⊓
  (⨅ n, ⨅ r : L.Relations n, ⨅ x : Fin n → M,
    agrees (H.relV r (e ∘ x)) (RelMap r x))

/-- Boolean value that e preserves and reflects all first-order formulas. -/
def elementary (e : M → Index B H.X) : B :=
  ⨅ n, ⨅ φ : L.Formula (Fin n), ⨅ x : Fin n → M,
    agrees (H.formula φ (e ∘ x)) (φ.Realize x)

theorem takeClasses (U : Ultra B) (hq : U.holds q)
    (e : M → Index B H.X) (he : q ≤ H.embedding e) :
    ∃ f : M ↪[L] H.Ground U, ∀ x, f x = H.cls U (e x) := by
  simp only [embedding, le_inf_iff, le_iInf_iff] at he
  obtain ⟨⟨heq, hop⟩, hr⟩ := he
  have hinj : Function.Injective (H.cls U ∘ e) := by
    intro x y h
    exact (agrees_iff U (U.up (heq x y) hq)).mp ((H.cls_eq U _ _).mp h)
  refine ⟨⟨⟨H.cls U ∘ e, hinj⟩, ?_, ?_⟩, fun x => rfl⟩
  · intro n f x
    exact ((H.cls_eq U _ _).mpr (U.up (hop n f x) hq)).trans
      (H.op_ground U f (e ∘ x)).symm
  · intro n r x
    exact (H.rel_ground U r (e ∘ x)).trans (agrees_iff U (U.up (hr n r x) hq))

theorem takeClassesElementary [Nonempty (Index B H.X)] (U : Ultra B) (hq : U.holds q)
    (e : M → Index B H.X) (he : q ≤ H.elementary e) :
    ∃ f : M ↪ₑ[L] H.Ground U, ∀ x, f x = H.cls U (e x) := by
  simp only [elementary, le_iInf_iff] at he
  refine ⟨⟨H.cls U ∘ e, ?_⟩, fun x => rfl⟩
  intro n φ x
  exact (H.truth_formula U φ (e ∘ x)).trans (agrees_iff U (U.up (he n φ x) hq))

/-- One ground host and one map on names for all forced sentences and
all named embeddings, including elementary embeddings. -/
def Reflects (q : B) (N : Type u) [L.Structure N] (c : Index B H.X → N) : Prop :=
  (∀ φ : L.Sentence, q ≤ H.sentence φ → N ⊨ φ) ∧
  (∀ (A : Type u) [L.Structure A] (e : A → Index B H.X), q ≤ H.embedding e →
    ∃ f : A ↪[L] N, ∀ x, f x = c (e x)) ∧
  (∀ (A : Type u) [L.Structure A] (e : A → Index B H.X), q ≤ H.elementary e →
    ∃ f : A ↪ₑ[L] N, ∀ x, f x = c (e x))

theorem reflects [Nonempty (Index B H.X)] (U : Ultra B) (hq : U.holds q) :
    H.Reflects q (H.Ground U) (H.cls U) :=
  ⟨fun φ h => (H.truth_sentence U φ).mpr (U.up h hq),
   fun _ _ => H.takeClasses U hq, fun _ _ => H.takeClassesElementary U hq⟩

end Host

/-- Proposition 16.3.2, single-host assertion. -/
theorem elementaryReflection [Infinite K] (H : Host L p) (hs : H.small K)
    (h : ∃ U : Ultra B, U.holds p ∧ SmallQuotient K U) :
    ∃ (N : Type u) (_ : L.Structure N), Nonempty N ∧ #N ≤ #K ∧
      ∃ c : Index B H.X → N, H.Reflects p N c := by
  obtain ⟨U, hu, hk⟩ := h
  have hp : ⊥ < p := bot_lt_iff_ne_bot.mpr (fun h => U.bot (h ▸ hu))
  have := H.nonempty hp hs
  exact ⟨H.Ground U, inferInstance, ⟨H.cls U this.some⟩, H.card_ground hp hs hu hk,
    H.cls U, H.reflects U hu⟩

end IU1632

#print axioms IU1632.Host.takeClasses
#print axioms IU1632.Host.takeClassesElementary
#print axioms IU1632.elementaryReflection
