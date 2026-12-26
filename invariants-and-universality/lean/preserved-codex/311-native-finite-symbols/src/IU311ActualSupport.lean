import IU311LeastMarked
import IU311MarkedTransport
import IU311ShapeExtension

open Set Function Filter Topology
open InvariantsUniversality.GregoryFragment
open InvariantsUniversality.RowCore InvariantsUniversality.RowPermutation
open IU311FiniteSymbols IU311MarkedBank IU311OrderedWindows IU311OrdinalReadout IU311Omit
open IU311CategoryDock IU311SameBankWitness IU311CrossBank IU311BoardLaw IU311LeastMarked
open IU311MarkedTransport IU311ShapeExtension
open scoped Classical IU311FiniteSymbols Topology

namespace IU311ActualSupport

noncomputable def payload {U : ℕ → Set ValueList} (B : ActualThreeColumnBank U) (x : Cantor) :
    Finset Cantor :=
  if h : ∃ F : Finset Cantor, ∃ m, (remaining B 0).point m (code F) = x then
    Classical.choose h else ∅

theorem payload_of_point {U : ℕ → Set ValueList} (B : ActualThreeColumnBank U) (F : Finset Cantor)
    (m : ℕ) : payload B ((remaining B 0).point m (code F)) = F := by
  let h : ∃ A : Finset Cantor, ∃ j, (remaining B 0).point j (code A) =
      (remaining B 0).point m (code F) := ⟨F,m,rfl⟩
  rw [payload,dite_eq_left h]
  obtain ⟨i,e⟩ := Classical.choose_spec h
  exact (Prod.mk.inj (placement_injective (remaining B 0)
    (a₁ := (i,Classical.choose h)) (a₂ := (m,F)) e)).2

def tupleUnion {n : ℕ} (s : Fin n → Xh) : Set Cantor := ⋃ i, (s i).val

theorem board_slot_support {U : ℕ → Set ValueList} {B : ActualThreeColumnBank U}
    {n : ℕ} {s : Fin n ↪ Xh} {p : Pattern n} (v : ActualBoard B s p) (i : ℕ) :
    let r := eraseMarker v.z i
    (∃ j, (remaining B 0).point j (code (payload B r)) = r) ∧
    meetColumn (fun j => (s j).val) (payload B r) = (tagIndices p i).1.val := by
  let a := (tagIndices p i).1
  have h : eraseMarker v.z i ∈ rowRange (physicalTail (tagIndices p) 1 v.z) a := by
    refine ⟨(tagIndices p i).2,?_⟩
    change v.z (1+(tagIndices p).symm (tagIndices p i)) = v.z (1+i)
    rw [Equiv.symm_apply_apply]
  rw [v.r a] at h
  obtain ⟨F,eq,j,hj⟩ := h
  have key : payload B (eraseMarker v.z i) = F := by rw [← hj,payload_of_point]
  dsimp only
  rw [key]
  exact ⟨⟨j,hj⟩,eq⟩

variable {K : Type} {m : K → ℕ} {H : ∀ k, ListObservation (m k)}
  {U : ℕ → Set ValueList} {B : ActualThreeColumnBank U} {w : Cantor}

noncomputable def sourceSupport (v : Witness m H B w) : Finset Cantor :=
  v.marks.biUnion (payload B)

theorem sourceSupport_contained (v : Witness m H B w) :
    (sourceSupport v : Set Cantor) ⊆ tupleUnion v.s := by
  intro r hr
  obtain ⟨a,ha,hr'⟩ := Finset.mem_biUnion.mp hr
  obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp ha
  have meq := (board_slot_support v.board i).2
  obtain ⟨j,hj⟩ := (tagIndices v.p i).1.property.2
  have hh : j ∈ meetColumn (fun k => (v.s k).val) (payload B (eraseMarker v.board.z i)) := by
    rw [meq]
    exact hj
  have le : (payload B (eraseMarker v.board.z i) : Set Cantor) ⊆ (v.s j).val := hh
  exact mem_iUnion.mpr ⟨j,le (eq.symm ▸ hr')⟩

/-- After the local column values of the actually decoded marked symbols
are unchanged, the original list label persists at the target input. -/
theorem witness_local_transfer (bank : GoodBank m H B) (v : Witness m H B w)
    (t : Fin (m v.k) ↪ Xh) (same : shape v.s = shape t)
    (agree : ∀ r ∈ sourceSupport v, ∀ i, r ∈ (v.s i).val ↔ r ∈ (t i).val) :
    w ∈ ((H v.k).value (t.trans (embedding (remaining B 0)))).val := by
  obtain ⟨u⟩ := actualBoard_exists B t v.p (v.shape_exact.trans same)
  let e := tagIndices v.p
  let x := eraseMarker v.board.z
  let y := eraseMarker u.z
  have can (i : ℕ) (hi : i ∈ v.F) : ∃ j, (e j).1 = (e i).1 ∧ y j = x i := by
    obtain ⟨⟨j,e'⟩,he⟩ := board_slot_support v.board i
    have sup : ∀ r ∈ payload B (x i), r ∈ sourceSupport v := fun r hr =>
      Finset.mem_biUnion.mpr ⟨x i,Finset.mem_image.mpr ⟨i,hi,rfl⟩,hr⟩
    have cols : meetColumn (fun k => (t k).val) (payload B (x i)) = (e i).1.val := by
      rw [← he]
      ext k
      change ((payload B (x i) : Set Cantor) ⊆ (t k).val) ↔
        ((payload B (x i) : Set Cantor) ⊆ (v.s k).val)
      exact ⟨fun hl _ hr => (agree _ (sup _ hr) k).mpr (hl hr),
        fun hl _ hr => (agree _ (sup _ hr) k).mp (hl hr)⟩
    have hc : x i ∈ columnSupply B 0 (fun k => (t k).val) (e i).1.val :=
      ⟨payload B (x i),cols,⟨j,e'⟩⟩
    rw [← u.r (e i).1] at hc
    obtain ⟨l,hl⟩ := hc
    refine ⟨e.symm ((e i).1,l),by simp,?_⟩
    exact hl
  let f (i : ℕ) := if hi : i ∈ v.F then (can i hi).choose else 0
  have real (i : ℕ) (hi : i ∈ v.F) : (e (f i)).1 = (e i).1 ∧ y (f i) = x i := by
    rw [show f i = (can i hi).choose from dite_eq_left hi]
    exact (can i hi).choose_spec
  have inj : Set.InjOn f (v.F : Set ℕ) := by
    intro a ha b hb eq
    apply v.board.tail_injective
    exact (real a ha).2.symm.trans ((congrArg y eq).trans (real b hb).2)
  have hS := sections_equal_under_actual_mark_matching
    (flatAnswers_invariant e Subtype.val (H v.k)) v.F (v.F.image f) f inj
    (by rw [Finset.coe_image]) (fun i hi => (real i hi).1) x y (fun i hi => (real i hi).2.symm)
  have hz : w ∈ sectionList (residual ValueList) (chartValue H ⟨v.k,v.p⟩) (v.F.image f) y := by
    change w ∈ sectionList (residual ValueList) (flatAnswers e Subtype.val (H v.k)) (v.F.image f) y
    rw [← hS]
    exact v.seen
  have actual := (bank.array u.z u.good).2 v.k v.p (v.F.image f) hz
  have out : chartValue H ⟨v.k,v.p⟩ y = ((H v.k).value (t.trans (embedding (remaining B 0)))).val :=
    flatAnswers_actual _ _ _ (actual_presents B 0 t v.p (v.shape_exact.trans same) _ u.r)
  exact out ▸ actual

def emitted (k : K) (s : Fin (m k) ↪ Xh) (w : Cantor) (B : ActualThreeColumnBank U) : Prop :=
  w ∈ ((H k).value (s.trans (embedding (remaining B 0)))).val

def intersectionSupport (m : K → ℕ) (H : ∀ k, ListObservation (m k))
    (B : ActualThreeColumnBank U) (w : Cantor) : Set Cantor :=
  {r | ∀ (k : K) (s : Fin (m k) ↪ Xh), emitted (H := H) k s w B → r ∈ tupleUnion s}

theorem least_source_at_occurrence (bank : GoodBank m H B) (positive : ∀ k, 0 < m k)
    {v : Witness m H B w} (least : Least v) (k : K) (s : Fin (m k) ↪ Xh)
    (hw : emitted (H := H) k s w B) :
    ∃ u : Witness m H B w, sourceSupport u = sourceSupport v ∧ u.k = k ∧ HEq u.s s := by
  obtain ⟨u,ku,su⟩ := witness_exists bank k (positive k) s hw
  obtain ⟨q,eq,kq,sq,_,_⟩ := least_works_at_every_occurrence bank least u
  exact ⟨q,congrArg (fun F : Finset Cantor => F.biUnion (payload B)) eq,kq.trans ku,sq.trans su⟩

/-- Actual printed intersection-support and locality in ordinary ZFC.
The finite set is cut from the genuine least raw marking, and the two
independent completions force equality with the literal global intersection. -/
theorem actual_finite_intersection_support (bank : GoodBank m H B) (positive : ∀ k, 0 < m k)
    (occurs : ∃ (k : K) (s : Fin (m k) ↪ Xh), emitted (H := H) k s w B) :
    ∃ F : Finset Cantor, (F : Set Cantor) = intersectionSupport m H B w ∧
      ∀ (k : K) (s t : Fin (m k) ↪ Xh), shape s = shape t →
        (∀ r ∈ F, ∀ i, r ∈ (s i).val ↔ r ∈ (t i).val) →
        (emitted (H := H) k s w B ↔ emitted (H := H) k t w B) := by
  obtain ⟨k,s,hw⟩ := occurs
  obtain ⟨v,_,_⟩ := witness_exists bank k (positive k) s hw
  obtain ⟨l,least⟩ := least_raw_marking bank ⟨v⟩
  let F := sourceSupport l
  have hocc (k : K) (s : Fin (m k) ↪ Xh) (hw : emitted (H := H) k s w B) :
      ∃ u : Witness m H B w, sourceSupport u = F ∧ u.k = k ∧ HEq u.s s :=
    least_source_at_occurrence bank positive least k s hw
  refine ⟨F,?_,?_⟩
  · ext r
    constructor
    · intro hr k s hw
      obtain ⟨u,he,hk,hs⟩ := hocc k s hw
      cases hk
      cases hs
      exact sourceSupport_contained u (he.symm ▸ hr)
    · intro hr
      obtain ⟨t,u,ht,hu,anchors,inter⟩ := two_injective_completions (positive l.k) l.s F
        (fun r hr => mem_iUnion.mp (sourceSupport_contained l hr))
      have vt : emitted (H := H) l.k t w B :=
        witness_local_transfer bank l t ht.symm (fun r hr i => ((anchors r hr i).1).symm)
      have vu : emitted (H := H) l.k u w B :=
        witness_local_transfer bank l u hu.symm (fun r hr i => ((anchors r hr i).2).symm)
      have rr : r ∈ tupleUnion t ∩ tupleUnion u := ⟨hr l.k t vt,hr l.k u vu⟩
      exact inter ▸ rr
  · intro k s t shapeEq agreement
    have imp (s t : Fin (m k) ↪ Xh) (he : shape s = shape t)
        (hloc : ∀ r ∈ F, ∀ i, r ∈ (s i).val ↔ r ∈ (t i).val)
        (emittedS : emitted (H := H) k s w B) : emitted (H := H) k t w B := by
      obtain ⟨v,eq,hk,hs⟩ := hocc k s emittedS
      cases hk
      cases hs
      exact witness_local_transfer bank v t he (fun r hr i => hloc r (eq ▸ hr) i)
    exact ⟨imp s t shapeEq agreement,imp t s shapeEq.symm (fun r hr i => (agreement r hr i).symm)⟩

end IU311ActualSupport

#print axioms IU311ActualSupport.sourceSupport_contained
#print axioms IU311ActualSupport.witness_local_transfer
#print axioms IU311ActualSupport.actual_finite_intersection_support
