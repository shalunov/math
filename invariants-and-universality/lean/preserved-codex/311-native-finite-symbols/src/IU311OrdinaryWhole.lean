import IU311InfiniteBlocks
import IU311BooleanCells

open Set Function Filter Topology
open InvariantsUniversality.GregoryFragment
open IU311FiniteSymbols IU311MarkedBank IU311OrdinalReadout IU311Omit IU311BoardLaw
open IU311ActualSupport IU311UnaryBlocks IU311UnaryTests IU311RepeatedSymbols IU311RepeatedSupport
open IU311InfiniteBlocks IU311BooleanCells
open scoped Classical IU311FiniteSymbols Topology

namespace IU311OrdinaryWhole

def out {K : Type} {m : K → ℕ} (H : ∀ k, ListObservation (m k))
    (e : Xh ↪ X) (k : K) (s : Fin (m k) ↪ Xh) : Set Cantor :=
  ((H k).value (s.trans e)).val

def Core {K : Type} {m : K → ℕ} (H : ∀ k, ListObservation (m k))
    (e : Xh ↪ X) (w : Cantor) : Set Cantor :=
  {r | ∀ (k : K) (s : Fin (m k) ↪ Xh), w ∈ out H e k s → r ∈ tupleUnion s}

def unOut {K : Type} {m : K → ℕ} (H : ∀ k, ListObservation (m k))
    (e : Xh ↪ X) (k : K) (one : m k = 1) (s : Xh) : Set Cantor :=
  out H e k (unaryTuple one s)

def block (A : Xh → Set Cantor) (C : Cantor → Set Cantor) (F : Finset Cantor) : Set Cantor :=
  {w | (∃ s, w ∈ A s) ∧ (F : Set Cantor) = C w}

def meetInput (s t : Xh) : Xh :=
  ⟨s.val ∩ t.val,s.property.mono inter_subset_left⟩

structure UnaryLaw (A : Xh → Set Cantor) (C : Cantor → Set Cantor) : Prop where
  pieces : ∀ s, A s = ⋃ F : Finset Cantor, ⋃ (_ : (F : Set Cantor) ⊆ s.val), block A C F
  disjoint : Pairwise (fun F G => Disjoint (block A C F) (block A C G))
  countable : ∀ F, (block A C F).Countable
  every_infinite : (∃ s t, A s ≠ A t) → ∀ F, (block A C F).Infinite

theorem original_core_of_cells {K : Type} {m : K → ℕ} (H : ∀ k, ListObservation (m k))
    (e : Xh ↪ X) (w : Cantor) : Core (extendLists H) e w = Core H e w := by
  ext r
  constructor
  · intro hr k s hs
    exact hr (Sum.inl k) s hs
  · intro hr k
    cases k with
    | inl j => exact hr j
    | inr c =>
      intro s h
      let zero : Fin (extendArity m (Sum.inr c)) := ⟨0,Nat.zero_lt_one⟩
      change w ∈ Cell (fun i => (slotList H c (e (s zero)) i).val) c.2.2 at h
      obtain ⟨i,hi⟩ := h.1
      have mem : r ∈ tupleUnion (unaryTuple (c.2.1 i).property (s zero)) :=
        hr (c.2.1 i).val _ hi
      rw [unary_tupleUnion] at mem
      exact mem_iUnion.mpr ⟨zero,mem⟩

noncomputable def finalCopy {U : ℕ → Set ValueList} (B : ActualThreeColumnBank U) : Xh ↪ X :=
  repeatEmbedding.trans (embedding (remaining B 0))

theorem final_lift {U : ℕ → Set ValueList} (B : ActualThreeColumnBank U) :
    ∃ L : Padded → Padded, Measurable L ∧
      ∀ q : Padded, denote (L q) = (finalCopy B ⟨denote q,denote_countable q⟩).val := by
  let D := remaining B 0
  refine ⟨lifted D ∘ repeatLift,(measurable_lifted D).comp repeatLift_measurable,?_⟩
  intro q
  change denote (lifted D (repeatLift q)) = stock D (supportSymbols (denote q))
  rw [denote_lifted,repeatLift_read]

theorem final_shape {U : ℕ → Set ValueList} (B : ActualThreeColumnBank U) {r : ℕ}
    (s : Fin r → Xh) :
    insert ∅ (range (meetColumn (fun i => (finalCopy B (s i)).val))) = shape s :=
  (stock_shape (remaining B 0) (fun i => (repeatEmbedding (s i)).val)).trans (shape_preserved s)

variable {K : Type} {m : K → ℕ} {H : ∀ k, ListObservation (m k)}
  {U : ℕ → Set ValueList} {B : ActualThreeColumnBank U}

theorem final_unary_law (bank : GoodBank m H B) (pos : ∀ k, 0 < m k)
    (uniform : UniformInclusion B H) (k : K) (one : m k = 1) :
    UnaryLaw (unOut H (finalCopy B) k one) (Core H (finalCopy B)) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro s
    ext w
    constructor
    · intro hw
      obtain ⟨F,Fcore,_⟩ := repeated_exact_support bank pos ⟨k,unaryTuple one s,hw⟩
      have hs : (F : Set Cantor) ⊆ s.val := by
        rw [Fcore]
        exact (repeated_unary_support bank pos k one ⟨s,hw⟩ s).mp hw
      exact mem_iUnion.mpr ⟨F,mem_iUnion.mpr ⟨hs,⟨⟨s,hw⟩,Fcore⟩⟩⟩
    · intro hw
      obtain ⟨F,hF,occ,eq⟩ := (mem_iUnion.mp hw).imp fun _ ht => mem_iUnion.mp ht
      apply (repeated_unary_support bank pos k one occ s).mpr
      change Core H (finalCopy B) w ⊆ s.val
      rw [← eq]
      exact hF
  · intro F G neq
    rw [Set.disjoint_left]
    intro w hw hg
    exact neq (Finset.coe_injective (hw.2.trans hg.2.symm))
  · exact repeated_block_countable bank pos k one
  · exact varying_every_block_infinite bank pos uniform k one

theorem final_shared_unary (bank : GoodBank m H B) (pos : ∀ k, 0 < m k)
    (i j : K) (oi : m i = 1) (oj : m j = 1) (s t : Xh) :
    unOut H (finalCopy B) i oi s ∩ unOut H (finalCopy B) j oj t =
      unOut H (finalCopy B) i oi (meetInput s t) ∩ unOut H (finalCopy B) j oj (meetInput s t) := by
  ext w
  constructor
  · rintro ⟨hs,ht⟩
    have a := (repeated_unary_support bank pos i oi ⟨s,hs⟩ s).mp hs
    have b := (repeated_unary_support bank pos j oj ⟨t,ht⟩ t).mp ht
    exact ⟨(repeated_unary_support bank pos i oi ⟨s,hs⟩ _).mpr (fun r hr => ⟨a hr,b hr⟩),
      (repeated_unary_support bank pos j oj ⟨t,ht⟩ _).mpr (fun r hr => ⟨a hr,b hr⟩)⟩
  · rintro ⟨hs,ht⟩
    have a := (repeated_unary_support bank pos i oi ⟨_,hs⟩ _).mp hs
    have b := (repeated_unary_support bank pos j oj ⟨_,ht⟩ _).mp ht
    exact ⟨(repeated_unary_support bank pos i oi ⟨_,hs⟩ s).mpr (a.trans inter_subset_left),
      (repeated_unary_support bank pos j oj ⟨_,ht⟩ t).mpr (b.trans inter_subset_right)⟩

structure PrintedZFC {J K : Type} (n : J → ℕ) (T : J → Type)
    (g : ∀ j, Tuple (n j) → T j) {m : K → ℕ} (H : ∀ k, ListObservation (m k))
    (e : Xh ↪ X) (M : Set Cantor) : Prop where
  cantor : Nonempty (Cantor ≃ₜ M)
  borel : ∃ L : Padded → Padded, Measurable L ∧
    ∀ q, denote (L q) = (e ⟨denote q,denote_countable q⟩).val
  shapes : ∀ (r : ℕ) (s : Fin r → Xh),
    insert ∅ (range (meetColumn (fun i => (e (s i)).val))) = shape s
  ordinals : ∀ j (s t : Fin (n j) ↪ Xh),
    shape s = shape t → g j (s.trans e) = g j (t.trans e)
  avoid : ∀ (k : K ⊕ CellKey m) (s : Fin (extendArity m k) ↪ Xh),
    Disjoint M (out (extendLists H) e k s)
  support : ∀ {w : Cantor},
    (∃ (k : K ⊕ CellKey m) (s : Fin (extendArity m k) ↪ Xh), w ∈ out (extendLists H) e k s) →
    ∃ F : Finset Cantor, (F : Set Cantor) = Core H e w ∧
      ∀ (k : K ⊕ CellKey m) (s t : Fin (extendArity m k) ↪ Xh), shape s = shape t →
        (∀ r ∈ F, ∀ i, r ∈ (s i).val ↔ r ∈ (t i).val) →
        (w ∈ out (extendLists H) e k s ↔ w ∈ out (extendLists H) e k t)
  unary : ∀ (k : K ⊕ CellKey m) (one : extendArity m k = 1),
    UnaryLaw (unOut (extendLists H) e k one) (Core H e)
  shared : ∀ (k j : K ⊕ CellKey m)
    (ok : extendArity m k = 1) (oj : extendArity m j = 1) (s t : Xh),
    unOut (extendLists H) e k ok s ∩ unOut (extendLists H) e j oj t =
      unOut (extendLists H) e k ok (meetInput s t) ∩ unOut (extendLists H) e j oj (meetInput s t)
  cells_cross : ∀ (r : ℕ) (forms : Fin r → UnaryKey m) (P Q : Finset (Fin r)),
    P ≠ Q → ∀ s t : Xh,
      Disjoint (cellValue H ⟨r,forms,P⟩ (e s)).val (cellValue H ⟨r,forms,Q⟩ (e t)).val

/-- Every clause of the original ordinary ZFC reading on the printed
positive-arity operations. The same witness works for all given Borel
lists and ordinal tests, including all exact finite Boolean cells. -/
theorem printed_3_1_1_ordinary {J K : Type} [Countable J] [Countable K]
    (n : J → ℕ) (T : J → Type) (d₀ : ∀ j, T j)
    (g : ∀ j, Tuple (n j) → T j) (hg : ∀ j, readable (g j))
    (m : K → ℕ) (positive : ∀ k, 0 < m k) (H : ∀ k, ListObservation (m k)) :
    ∃ (e : Xh ↪ X) (M : Set Cantor), PrintedZFC n T g H e M := by
  let l : K ⊕ CellKey m → ℕ := extendArity m
  let L : ∀ k, ListObservation (l k) := extendLists H
  have pos (k : K ⊕ CellKey m) : 0 < l k := by
    cases k with
    | inl i => exact positive i
    | inr c => exact Nat.zero_lt_one
  obtain ⟨U,B,bank,uniform,rd,om⟩ := actual_bank_with_unary_inclusions n T d₀ g hg l L
  let e := finalCopy B
  refine ⟨e,range (B.point 0),⟨⟨reservedCantor B 0⟩,final_lift B,fun _ s => final_shape B s,
    ?_,?_,?_,?_,final_shared_unary bank pos,?_⟩⟩
  · intro j s t h
    have eq : shape (s.trans repeatEmbedding) = shape (t.trans repeatEmbedding) :=
      (shape_preserved s).trans (h.trans (shape_preserved t).symm)
    exact rd j (s.trans repeatEmbedding) (t.trans repeatEmbedding) eq
  · intro k s
    exact om k (s.trans repeatEmbedding)
  · intro w occ
    obtain ⟨F,eq,h⟩ := repeated_exact_support bank pos occ
    exact ⟨F,eq.trans (original_core_of_cells H e w),h⟩
  · intro k one
    have eu := final_unary_law bank pos uniform k one
    have eq : Core L (finalCopy B) = Core H (finalCopy B) :=
      funext (original_core_of_cells H e)
    rw [eq] at eu
    exact eu
  · intro r forms P Q neq s t
    rw [Set.disjoint_left]
    intro w ws wt
    have same := final_shared_unary bank pos
      (Sum.inr (⟨r,forms,P⟩ : CellKey m)) (Sum.inr (⟨r,forms,Q⟩ : CellKey m)) rfl rfl s t
    have wi : w ∈ unOut L e (Sum.inr (⟨r,forms,P⟩ : CellKey m)) rfl s ∩
        unOut L e (Sum.inr (⟨r,forms,Q⟩ : CellKey m)) rfl t := ⟨ws,wt⟩
    rw [same] at wi
    exact (Set.disjoint_left.mp (different_cells_disjoint neq)) wi.1 wi.2

end IU311OrdinaryWhole

#print axioms IU311OrdinaryWhole.original_core_of_cells
#print axioms IU311OrdinaryWhole.printed_3_1_1_ordinary
