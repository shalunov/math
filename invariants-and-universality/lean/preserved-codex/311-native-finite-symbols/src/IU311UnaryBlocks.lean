import IU311ActualSupport

open Set Function Filter Topology
open InvariantsUniversality.GregoryFragment
open IU311FiniteSymbols IU311MarkedBank IU311OrdinalReadout IU311Omit
open IU311NativeList IU311BoardLaw IU311ActualSupport
open scoped Classical IU311FiniteSymbols Topology

namespace IU311UnaryBlocks

def unaryTuple {W : Type} {n : ℕ} (one : n = 1) (s : W) : Fin n ↪ W :=
  ⟨fun _ => s,fun i j _ => Fin.ext (by have hi := i.isLt; have hj := j.isLt; omega)⟩

theorem unary_tupleUnion {n : ℕ} (one : n = 1) (s : Xh) :
    tupleUnion (unaryTuple one s) = s.val := by
  ext r
  constructor
  · intro h
    obtain ⟨_,h⟩ := mem_iUnion.mp h
    exact h
  · intro hr
    exact mem_iUnion.mpr ⟨⟨0,by omega⟩,hr⟩

theorem unary_same_shape {n : ℕ} (one : n = 1) (s t : Xh) :
    shape (unaryTuple one s) = shape (unaryTuple one t) := by
  have shapeEq (u : Xh) : shape (unaryTuple one u) = insert ∅ ({univ} : Set (Set (Fin n))) := by
    ext A
    simp only [shape,mem_insert_iff,mem_range,mem_singleton_iff]
    constructor
    · rintro (eq | ⟨F,rfl⟩)
      · exact Or.inl eq
      · by_cases h : (F : Set Cantor) ⊆ u.val
        · exact Or.inr (Set.eq_univ_of_forall fun _ => h)
        · exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun _ ha => h ha)
    · rintro (eq | rfl)
      · exact Or.inl eq
      · exact Or.inr ⟨∅,Set.eq_univ_of_forall fun _ => by simp [meetColumn]⟩
  rw [shapeEq s,shapeEq t]

variable {K : Type} {m : K → ℕ} {H : ∀ k, ListObservation (m k)}
  {U : ℕ → Set ValueList} {B : ActualThreeColumnBank U}

def uEmit (k : K) (one : m k = 1) (s : Xh) (w : Cantor) : Prop :=
  emitted (H := H) k (unaryTuple one s) w B

theorem unary_value_support (bank : GoodBank m H B) (pos : ∀ k, 0 < m k)
    (k : K) (one : m k = 1) {w : Cantor} (somewhere : ∃ t : Xh, uEmit (H := H) (B := B) k one t w)
    (s : Xh) :
    uEmit (H := H) (B := B) k one s w ↔ intersectionSupport m H B w ⊆ s.val := by
  obtain ⟨t,ht⟩ := somewhere
  obtain ⟨F,hF,locality⟩ := actual_finite_intersection_support bank pos
    ⟨k,unaryTuple one t,ht⟩
  constructor
  · intro hs r hr
    simpa only [unary_tupleUnion] using hr k (unaryTuple one s) hs
  · intro hs
    have htF : (F : Set Cantor) ⊆ t.val := by
      intro r hr
      have hc : r ∈ intersectionSupport m H B w := hF ▸ hr
      simpa only [unary_tupleUnion] using hc k (unaryTuple one t) ht
    exact (locality k (unaryTuple one t) (unaryTuple one s) (unary_same_shape one t s)
      (fun r hr _ => ⟨fun _ => hs (hF ▸ hr),fun _ => htF hr⟩)).mp ht

def blockFor (k : K) (one : m k = 1) (F : Finset Cantor) : Set Cantor :=
  {w | (∃ t : Xh, uEmit (H := H) (B := B) k one t w) ∧
    (F : Set Cantor) = intersectionSupport m H B w}

theorem unary_decomposition (bank : GoodBank m H B) (pos : ∀ k, 0 < m k)
    (k : K) (one : m k = 1) (s : Xh) :
    {w | uEmit (H := H) (B := B) k one s w} =
      ⋃ F : Finset Cantor, ⋃ (_ : (F : Set Cantor) ⊆ s.val), blockFor (H := H) (B := B) k one F := by
  ext w
  constructor
  · intro hs
    obtain ⟨F,eq,_⟩ := actual_finite_intersection_support bank pos ⟨k,unaryTuple one s,hs⟩
    have h : (F : Set Cantor) ⊆ s.val := by
      rw [eq]
      exact (unary_value_support bank pos k one ⟨s,hs⟩ s).mp hs
    exact mem_iUnion.mpr ⟨F,mem_iUnion.mpr ⟨h,⟨⟨s,hs⟩,eq⟩⟩⟩
  · intro hs
    obtain ⟨F,hF,occ,eq⟩ := (mem_iUnion.mp hs).imp fun _ ht => mem_iUnion.mp ht
    apply (unary_value_support bank pos k one occ s).mpr
    rw [← eq]
    exact hF

theorem blockFor_disjoint (k : K) (one : m k = 1) :
    Pairwise (fun F G => Disjoint (blockFor (H := H) (B := B) k one F)
      (blockFor (H := H) (B := B) k one G)) := by
  intro F G hn
  rw [Set.disjoint_left]
  intro w hw hg
  exact hn (Finset.coe_injective (hw.2.trans hg.2.symm))

theorem blockFor_countable (bank : GoodBank m H B) (pos : ∀ k, 0 < m k)
    (k : K) (one : m k = 1) (F : Finset Cantor) : (blockFor (H := H) (B := B) k one F).Countable := by
  let s : Xh := ⟨F,F.finite_toSet.countable⟩
  apply (((H k).value ((unaryTuple one s).trans (embedding (remaining B 0)))).property).mono
  intro w h
  apply (unary_value_support bank pos k one h.1 s).mpr
  rw [← h.2]

theorem shared_unary_exact (bank : GoodBank m H B) (pos : ∀ k, 0 < m k)
    (i j : K) (oi : m i = 1) (oj : m j = 1) (s t : Xh) :
    let both : Xh := ⟨s.val ∩ t.val,s.property.mono inter_subset_left⟩
    {w | uEmit (H := H) (B := B) i oi s w ∧ uEmit (H := H) (B := B) j oj t w} =
      {w | uEmit (H := H) (B := B) i oi both w ∧ uEmit (H := H) (B := B) j oj both w} := by
  dsimp only
  ext w
  constructor
  · rintro ⟨hs,ht⟩
    have h := (unary_value_support bank pos i oi ⟨s,hs⟩ s).mp hs
    have h' := (unary_value_support bank pos j oj ⟨t,ht⟩ t).mp ht
    exact ⟨(unary_value_support bank pos i oi ⟨s,hs⟩ _).mpr (fun r hr => ⟨h hr,h' hr⟩),
      (unary_value_support bank pos j oj ⟨t,ht⟩ _).mpr (fun r hr => ⟨h hr,h' hr⟩)⟩
  · rintro ⟨hs,ht⟩
    have a := (unary_value_support bank pos i oi ⟨_,hs⟩ _).mp hs
    have b := (unary_value_support bank pos j oj ⟨_,ht⟩ _).mp ht
    exact ⟨(unary_value_support bank pos i oi ⟨_,hs⟩ s).mpr (a.trans inter_subset_left),
      (unary_value_support bank pos j oj ⟨_,ht⟩ t).mpr (b.trans inter_subset_right)⟩

end IU311UnaryBlocks

#print axioms IU311UnaryBlocks.unary_decomposition
#print axioms IU311UnaryBlocks.blockFor_disjoint
#print axioms IU311UnaryBlocks.shared_unary_exact
