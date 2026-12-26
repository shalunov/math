module

public import InvariantsAndUniversality.Universality.RootValency.HostCoverage
public import Mathlib.ModelTheory.Bundled
public import Mathlib.ModelTheory.Complexity
public import Mathlib.ModelTheory.Skolem

/-!
# Corollary 15.7.2, equality of the two universality numbers

The family is indexed by the very same type in each direction. Only the
intermediate extension need exceed the bound. Its elementary submodel
contains the image of the original guest or host.
-/

@[expose] public section
open FirstOrder FirstOrder.Language Cardinal
open scoped Classical
universe u v

namespace IU.Root.Ch17.JointGroups
noncomputable section

variable {L : Language.{u,u}} {T S : L.Theory}

abbrev IUModel (T : L.Theory) := Theory.ModelType.{u,u,u} T

/-- Semantic definition of a model companion: mutual embeddability of the
two classes of models, with every embedding between companion models elementary. -/
structure SemanticModelCompanion (T S : L.Theory) : Prop where
  extend : ∀ M : IUModel T, ∃ N : IUModel S, Nonempty (M ↪[L] N)
  back : ∀ M : IUModel S, ∃ N : IUModel T, Nonempty (M ↪[L] N)
  elementary : ∀ (M N : IUModel S) (e : M ↪[L] N), ∃ f : M ↪ₑ[L] N, ⇑f = ⇑e

theorem SemanticModelCompanion.models (h : SemanticModelCompanion T S)
    [T.IsUniversal] (M : IUModel S) : M ⊨ T := by
  obtain ⟨N, ⟨e⟩⟩ := h.back M
  exact Theory.IsUniversal.models_of_embedding e

/-- Apply downward Löwenheim–Skolem around the embedded copy if necessary. -/
theorem SemanticModelCompanion.bounded (h : SemanticModelCompanion T S)
    {κ : Cardinal.{u}} (hω : ℵ₀ ≤ κ) (hL : L.card ≤ κ) (M : IUModel T) (hM : #M ≤ κ) :
    ∃ N : IUModel S, #N ≤ κ ∧ Nonempty (M ↪[L] N) := by
  obtain ⟨N, ⟨e⟩⟩ := h.extend M
  rcases le_total (#N) κ with hN | hN
  · exact ⟨N, hN, ⟨e⟩⟩
  have him : #(Set.range (e : M → N)) ≤ κ := mk_range_le.trans hM
  obtain ⟨P, hp, hsize⟩ := exists_elementarySubstructure_card_eq L
    (Set.range (e : M → N)) κ hω (lift_le.mpr him) (lift_le.mpr hL) (lift_le.mpr hN)
  exact ⟨P.toModel S, (lift_inj.mp hsize).le,
    ⟨e.codRestrict P.toSubstructure fun x => hp ⟨x, rfl⟩⟩⟩

abbrev BoundedIUModel (T : L.Theory) (a : Cardinal.{u}) :=
  {M : IUModel T // #M ≤ a}

def embeddingCover (T : L.Theory) (a b : Cardinal.{u}) (I : Type v) : Prop :=
  ∃ F : I → BoundedIUModel T b,
    ∀ M : BoundedIUModel T a, ∃ i, Nonempty (M.val ↪[L] (F i).val)

def elementaryCover (S : L.Theory) (a b : Cardinal.{u}) (I : Type v) : Prop :=
  ∃ F : I → BoundedIUModel S b,
    ∀ M : BoundedIUModel S a, ∃ i, Nonempty (M.val ↪ₑ[L] (F i).val)

/-- Enlarge the hosts in the forward direction and the guests in the reverse direction. -/
theorem SemanticModelCompanion.covers (h : SemanticModelCompanion T S) [T.IsUniversal]
    {a b : Cardinal.{u}} (ha : ℵ₀ ≤ a) (hab : a ≤ b) (hL : L.card ≤ a) (I : Type v) :
    embeddingCover T a b I ↔ elementaryCover S a b I := by
  constructor
  · rintro ⟨F, hF⟩
    have step := fun i => h.bounded (ha.trans hab) (hL.trans hab) (F i).val (F i).property
    let G : I → BoundedIUModel S b :=
      fun i => ⟨(step i).choose, (step i).choose_spec.1⟩
    refine ⟨G, fun M => ?_⟩
    obtain ⟨i, ⟨e⟩⟩ := hF ⟨(h.models M.val).bundled, M.property⟩
    obtain ⟨f⟩ := (step i).choose_spec.2
    obtain ⟨g, _⟩ := h.elementary M.val (G i).val (f.comp e)
    exact ⟨i, ⟨g⟩⟩
  · rintro ⟨G, hG⟩
    refine ⟨fun i => ⟨(h.models (G i).val).bundled, (G i).property⟩, fun M => ?_⟩
    obtain ⟨N, hN, ⟨e⟩⟩ := h.bounded ha hL M.val M.property
    obtain ⟨i, ⟨f⟩⟩ := hG ⟨N, hN⟩
    exact ⟨i, ⟨f.toEmbedding.comp e⟩⟩

/-- The book's bounded cover is equivalent to a covering family with a bounded index type. -/
private theorem indexed_iff_cofinal {X Y : Type v} (R : X → Y → Prop) (q : Cardinal.{v}) :
    (∃ I : Type v, #I ≤ q ∧ ∃ F : I → Y, ∀ x, ∃ i, R x (F i)) ↔ CofinalAt R q := by
  constructor
  · rintro ⟨I, hI, F, hF⟩
    refine ⟨Set.range F, mk_range_le.trans hI, fun x => ?_⟩
    obtain ⟨i, hi⟩ := hF x
    exact ⟨F i, ⟨i, rfl⟩, hi⟩
  · rintro ⟨A, hA, h⟩
    refine ⟨A, hA, Subtype.val, fun x => ?_⟩
    obtain ⟨y, hy, hxy⟩ := h x
    exact ⟨⟨y, hy⟩, hxy⟩

def embeddingNumber (T : L.Theory) (a b : Cardinal.{u}) : Cardinal.{u+1} :=
  sInf {q | CofinalAt (fun (M : BoundedIUModel T a) (N : BoundedIUModel T b) =>
    Nonempty (M.val ↪[L] N.val)) q}

def elementaryNumber (S : L.Theory) (a b : Cardinal.{u}) : Cardinal.{u+1} :=
  sInf {q | CofinalAt (fun (M : BoundedIUModel S a) (N : BoundedIUModel S b) =>
    Nonempty (M.val ↪ₑ[L] N.val)) q}

/-- Corollary 15.7.2 (uni:mbo:theories), first sentence. The numbers live
in the universe of the class of all bundled models. -/
theorem companion_universality_number [T.IsUniversal] (h : SemanticModelCompanion T S)
    {a b : Cardinal.{u}} (ha : ℵ₀ ≤ a) (hab : a ≤ b) (hL : L.card ≤ a) :
    embeddingNumber T a b = elementaryNumber S a b := by
  apply congrArg sInf
  apply Set.ext
  intro q
  simp only [Set.mem_ofPred_eq, ← indexed_iff_cofinal]
  exact exists_congr fun I => and_congr_right fun _ => h.covers ha hab hL I

#print axioms SemanticModelCompanion.models
#print axioms SemanticModelCompanion.bounded
#print axioms SemanticModelCompanion.covers
#print axioms companion_universality_number
end
end IU.Root.Ch17.JointGroups
