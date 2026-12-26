import IU321Mixed
import IU321Positive

/-! Borel verification for the converse direction in ZFC. Every predicate
of an actual finite joint shape is Borel on padded arrays. This argument
is independent of the finite algebra deciding which predicates occur. -/

open Set Function InvariantsUniversality.RowPermutation

namespace IU321

variable {α : Type*} [Finite α]

/-- A finite intersection is determined by a choice of a separating
point for each excluded coordinate. Bottom is inserted separately. -/
theorem mem_shape_iff (s : α → Xh) (U : Set α) :
    U ∈ shape s ↔ U = ∅ ∨
      ∀ j : ↥(Uᶜ), ∃ r : C, (∀ i ∈ U, r ∈ (s i).1) ∧ r ∉ (s j).1 := by
  classical
  constructor
  · rintro (rfl | ⟨D, rfl⟩)
    · exact Or.inl rfl
    right
    intro j
    have hj : ¬∀ r ∈ D, r ∈ (s j).1 := j.2
    obtain ⟨r, hr⟩ := not_forall.mp hj
    obtain ⟨hrD, hnr⟩ := not_imp.mp hr
    exact ⟨r, fun i hi => hi r hrD, hnr⟩
  · rintro (rfl | h)
    · exact bottom_mem _
    choose r hr hnr using h
    obtain ⟨D, hD⟩ := (finite_range r).exists_finset_coe
    refine Or.inr ⟨D, ?_⟩
    ext i
    constructor
    · intro hi
      by_contra hn
      let j : ↥(Uᶜ) := ⟨i, hn⟩
      have hj : r j ∈ (D : Set C) := hD.symm ▸ mem_range_self j
      exact hnr j (hi (r j) hj)
    · intro hi x hx
      have hx' : x ∈ range r := hD ▸ (show x ∈ (D : Set C) from hx)
      obtain ⟨j, rfl⟩ := hx'
      exact hr j i hi

theorem measurable_shape_mem (U : Set α) :
    Measurable fun a : α → ENum => U ∈ shape (denote ∘ a) := by
  classical
  rcases U.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
  · simp only [bottom_mem]
    exact measurable_const
  have key (a : α → ENum) (j : ↥(Uᶜ)) :
      (∃ r : C, (∀ i ∈ U, r ∈ (denote (a i)).1) ∧ r ∉ (denote (a j)).1) ↔
      ∃ k, a u k ≠ none ∧ (∀ i, i ∈ U → ∃ l, a i l = a u k) ∧
        ¬∃ l, a j l = a u k := by
    constructor
    · rintro ⟨r, hr, hnr⟩
      obtain ⟨k, hk⟩ := hr u hu
      refine ⟨k, ?_⟩
      rw [hk]
      exact ⟨Option.some_ne_none _, hr, hnr⟩
    · rintro ⟨k, hk, hr, hnr⟩
      obtain ⟨r, h⟩ := Option.ne_none_iff_exists.mp hk
      rw [← h] at hr hnr
      exact ⟨r, hr, hnr⟩
  simp_rw [mem_shape_iff, comp_apply, key]
  refine measurable_const.or (.forall fun j => .exists fun k => ?_)
  have slot (i : α) (l : ℕ) : Measurable fun a : α → ENum => a i l :=
    (measurable_pi_apply l).comp (measurable_pi_apply i)
  have occurs (i : α) : Measurable fun a : α → ENum => ∃ l, a i l = a u k :=
    .exists fun l => measurable_slot_eq (slot i l) (slot u k)
  exact (measurable_slot_eq (slot u k) measurable_const).not.and
    ((Measurable.forall fun i => measurable_const.imp (occurs i)).and (occurs j).not)

theorem measurable_shape_predicate (P : Set (Set α) → Prop) :
    Measurable fun a : α → ENum => P (shape (denote ∘ a)) := by
  have key (s : Set (Set α)) : P s ↔ ∃ A, P A ∧ ∀ U, U ∈ s ↔ U ∈ A := by
    constructor
    · exact fun h => ⟨s, h, fun _ => Iff.rfl⟩
    · rintro ⟨A, h, he⟩
      rwa [Set.ext he]
  simp_rw [fun a : α → ENum => key (shape (denote ∘ a))]
  exact .exists fun A => measurable_const.and
    (.forall fun U => (measurable_shape_mem U).iff measurable_const)

/-- Restriction of a rule on the full carrier to the original domain.
This is an injection of sets, with no choice of an enumeration. -/
def inclusion : X ↪ Xh :=
  ⟨forgetX, fun _ _ h => Subtype.ext (congrArg (fun x : Xh => x.1) h)⟩

variable {I Y : Type*} (n : I → ℕ) (g : ∀ i, (Fin (n i) ↪ Xh) → Y)

def restrictRule (i : I) (x : Fin (n i) ↪ X) : Y := g i (x.trans inclusion)

/-- An equality rule on the full carrier indexed by its actual joint shape. -/
def ByJointShape : Prop :=
  ∀ (i j : I) (s s' : Fin (n i) ↪ Xh) (t t' : Fin (n j) ↪ Xh),
    shape (joint s t) = shape (joint s' t') →
    (g i s = g j t ↔ g i s' = g j t')

theorem restrictRule_same_copy (hg : ByJointShape n g) {e : Xh ↪ X}
    (he : PreservesShapes e) (i j : I) (s : Fin (n i) ↪ Xh) (t : Fin (n j) ↪ Xh) :
    restrictRule n g i (s.trans e) = restrictRule n g j (t.trans e) ↔ g i s = g j t := by
  apply hg
  have h : joint ((s.trans e).trans inclusion) ((t.trans e).trans inclusion) =
      forgetX ∘ e ∘ joint s t := funext fun a => by cases a <;> rfl
  rw [h]
  exact he.on_finite _

/-- Converse Borel check. An arbitrary answer assignment whose equalities
are determined by actual joint shapes satisfies the original mixed test
upon restriction. This needs no measurable structure on its target. -/
theorem mixedBorel_restrictRule (hg : ByJointShape n g) :
    MixedBorel n (restrictRule n g) := by
  intro i j
  let A := (Fin (n i) → ENum) × (Fin (n j) → ENum)
  let c : A → (Fin (n i) ⊕ Fin (n j) → ENum) := fun z => Sum.elim z.1 z.2
  have hc : Measurable c := by
    apply Measurable.of_eval
    rintro (a | b)
    · exact (measurable_pi_apply a).comp measurable_fst
    · exact (measurable_pi_apply b).comp measurable_snd
  let P := fun U => ∃ s t, shape (joint s t) = U ∧ g i s = g j t
  have hmeas : MeasurableSet {z : A | P (shape (denote ∘ c z))} :=
    ((measurable_shape_predicate P).comp hc).setOf
  have shape_eq (z : A) (s : Fin (n i) ↪ X) (t : Fin (n j) ↪ X)
      (hs : Presents z.1 s) (ht : Presents z.2 t) :
      shape (joint (s.trans inclusion) (t.trans inclusion)) = shape (denote ∘ c z) := by
    apply congrArg shape
    funext x
    cases x with
    | inl a => exact Subtype.ext (hs a).symm
    | inr b => exact Subtype.ext (ht b).symm
  have h : equalArrays n (restrictRule n g) i j =
      (Valid (n i) ×ˢ Valid (n j)) ∩ {z : A | P (shape (denote ∘ c z))} := by
    ext z
    constructor
    · rintro ⟨s, t, hs, ht, hst⟩
      exact ⟨⟨⟨s, hs⟩, ⟨t, ht⟩⟩, s.trans inclusion, t.trans inclusion, shape_eq z s t hs ht, hst⟩
    · rintro ⟨⟨⟨s, hs⟩, ⟨t, ht⟩⟩, u, v, huv, hgv⟩
      exact ⟨s, t, hs, ht, (hg i j _ _ _ _ (huv.trans (shape_eq z s t hs ht).symm)).mp hgv⟩
  rw [h]
  exact ((measurableSet_valid _).prod (measurableSet_valid _)).inter hmeas

end IU321
