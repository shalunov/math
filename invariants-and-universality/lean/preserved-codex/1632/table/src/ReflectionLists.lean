import ReflectionMaps
import ReflectionDiagrams

/-! §16.3.2, lines 3199–3203 and 3218–3222. A positive decision of
the index, a member meeting that decision, and, for a complete theory,
one common elementary extension at each index. -/
noncomputable section
namespace IU1632
open FirstOrder FirstOrder.Language Cardinal
universe u
variable {B K τ J : Type u} [CompleteBooleanAlgebra B] {L : Language.{u,u}} {p : B}

structure Family (K : Type u) (p : B) where
  I : Type u
  size : #I ≤ #K
  U : I → Ultra B
  through : ∀ i, (U i).holds p
  bound : ∀ i, SmallQuotient K (U i)
  meets : ∀ q : B, ⊥ < q → q ≤ p → ∃ i, (U i).holds q

variable (H : τ → Host L p) (N : J → Type u) [∀ j, L.Structure (N j)]

/-- The same ground list works for every ground guest. The two antecedents
are the Boolean values of existence of an embedding into some list member. -/
def Covers : Prop :=
  (∀ (M : Type u) [L.Structure M],
    p ≤ ⨆ t, ⨆ e : M → Index B (H t).X, (H t).embedding e →
    ∃ j, Nonempty (M ↪[L] N j)) ∧
  (∀ (M : Type u) [L.Structure M],
    p ≤ ⨆ t, ⨆ e : M → Index B (H t).X, (H t).elementary e →
    ∃ j, Nonempty (M ↪ₑ[L] N j))

/-- At any nonzero q below p, some ground host preserves the entire
theory and all named maps forced there for the decided member. -/
def Descends : Prop :=
  ∀ (t : τ) (q : B), ⊥ < q → q ≤ p →
    ∃ (j : J) (c : Index B (H t).X → N j), (H t).Reflects q (N j) c

private theorem decide {E : τ → Type u} (hp : ⊥ < p) (f : ∀ t, E t → B)
    (h : p ≤ ⨆ t, ⨆ e, f t e) :
    ∃ t e, ⊥ < p ⊓ f t e := by
  by_contra hn
  apply hp.not_ge
  calc
    p = p ⊓ (⨆ t, ⨆ e, f t e) := (inf_eq_left.mpr h).symm
    _ ≤ ⊥ := by
      simp only [inf_iSup_eq, iSup_le_iff]
      exact fun t e => not_not.mp fun he => hn ⟨t, e, bot_lt_iff_ne_bot.mpr fun eq => he eq.le⟩

theorem covers_of_descends (hp : ⊥ < p) (d : Descends H N) : Covers H N := by
  constructor
  · intro M s h
    obtain ⟨t, e, hq⟩ := decide hp
      (fun t (e : M → Index B (H t).X) => (H t).embedding e) h
    obtain ⟨j, c, _, he, _⟩ := d t _ hq inf_le_left
    exact ⟨j, ⟨(he M e inf_le_right).choose⟩⟩
  · intro M s h
    obtain ⟨t, e, hq⟩ := decide hp
      (fun t (e : M → Index B (H t).X) => (H t).elementary e) h
    obtain ⟨j, c, _, _, he⟩ := d t _ hq inf_le_left
    exact ⟨j, ⟨(he M e inf_le_right).choose⟩⟩

variable [Infinite K]

/-- Proposition 16.3.2, the κ · |τ| list. -/
theorem listReflection (hp : ⊥ < p) (hs : ∀ t, (H t).small K) (F : Family K p) :
    ∃ (A : Type u) (M : A → Type u) (_ : ∀ j, L.Structure (M j)),
      #A ≤ #K * #τ ∧ (∀ j, Nonempty (M j) ∧ #(M j) ≤ #K) ∧
      Descends H M ∧ Covers H M := by
  let M (j : F.I × τ) := (H j.2).Ground (F.U j.1)
  have d : Descends H M := by
    intro t q hq hqp
    obtain ⟨i, hi⟩ := F.meets q hq hqp
    have := (H t).nonempty hp (hs t)
    exact ⟨(i,t), (H t).cls (F.U i), (H t).reflects _ hi⟩
  refine ⟨F.I × τ, M, inferInstance, ?_, ?_, d, covers_of_descends H M hp d⟩
  · rw [mk_prod, lift_id, lift_id]
    exact mul_le_mul' F.size le_rfl
  · rintro ⟨i,t⟩
    exact ⟨⟨(H t).cls _ ((H t).nonempty hp (hs t)).some⟩,
      (H t).card_ground hp (hs t) (F.through i) (F.bound i)⟩

omit [Infinite K] in
private theorem extendReflection {q : B} (A : Host L p) {M P : Type u}
    [L.Structure M] [L.Structure P] (e : M ↪ₑ[L] P) (c : Index B A.X → M)
    (h : A.Reflects q M c) : A.Reflects q P (e ∘ c) := by
  refine ⟨fun φ hφ => (e.map_sentence φ).mp (h.1 φ hφ), ?_, ?_⟩
  · intro X s f hf
    obtain ⟨g, hg⟩ := h.2.1 X f hf
    exact ⟨e.toEmbedding.comp g, fun x => congrArg e (hg x)⟩
  · intro X s f hf
    obtain ⟨g, hg⟩ := h.2.2 X f hf
    exact ⟨e.comp g, fun x => congrArg e (hg x)⟩

/-- Proposition 16.3.2, use the original index type for a complete theory. -/
theorem completeReflection (hp : ⊥ < p) (hs : ∀ t, (H t).small K) (F : Family K p)
    (hL : L.card ≤ #K) {T : L.Theory} (hT : T.IsComplete)
    (ht : ∀ t, ∀ φ ∈ T, p ≤ (H t).sentence φ) :
    ∃ (M : τ → Type u) (_ : ∀ t, L.Structure (M t)),
      (∀ t, Nonempty (M t) ∧ (M t ⊨ T) ∧ #(M t) ≤ #K) ∧
      (∀ (t : τ) (q : B), ⊥ < q → q ≤ p →
        ∃ c : Index B (H t).X → M t, (H t).Reflects q (M t) c) ∧ Covers H M := by
  have atIndex (t : τ) :
      ∃ (P : Type u) (_ : L.Structure P), Nonempty P ∧ (P ⊨ T) ∧ #P ≤ #K ∧
        ∀ i, Nonempty ((H t).Ground (F.U i) ↪ₑ[L] P) := by
    have hn := (H t).nonempty hp (hs t)
    have hall : ∀ i, Nonempty ((H t).Ground (F.U i)) :=
      fun i => ⟨(H t).cls (F.U i) hn.some⟩
    have hm : ∀ i, (H t).Ground (F.U i) ⊨ T := fun i => (Theory.model_iff _).mpr
      (fun φ hφ => ((H t).reflects _ (F.through i)).1 φ (ht t φ hφ))
    exact commonExtension (infinite_iff.mp inferInstance) hL hT F.size
      (fun i => (H t).Ground (F.U i))
      (fun i => (H t).card_ground hp (hs t) (F.through i) (F.bound i))
  choose M s hM using atIndex
  have h (t : τ) (q : B) (hq : ⊥ < q) (hqp : q ≤ p) :
      ∃ c : Index B (H t).X → M t, (H t).Reflects q (M t) c := by
    obtain ⟨i, hi⟩ := F.meets q hq hqp
    obtain ⟨e⟩ := (hM t).2.2.2 i
    have := (H t).nonempty hp (hs t)
    exact ⟨_, extendReflection (H t) e _ ((H t).reflects _ hi)⟩
  exact ⟨M, s, fun t => ⟨(hM t).1, (hM t).2.1, (hM t).2.2.1⟩,
    h, covers_of_descends H M hp (fun t q hq hqp => ⟨t, h t q hq hqp⟩)⟩

end IU1632

#print axioms IU1632.covers_of_descends
#print axioms IU1632.listReflection
#print axioms IU1632.completeReflection
