import CountSection

/-! §3.3.2, L442–454. The direct comparability graph, its enumerated Borel
lift and transport along an induced graph copy. The host refinement of L449–451
is an explicit boundary of the transfer result. -/
namespace InvariantsUniversality.CountArity
open Set Function
open scoped Classical
universe u v

/-- Every bit sequence occurs on a genuine countably infinite family of
countably infinite subsets, with no repeated vertices in the chain model. -/
theorem literal (r : Cantor) : ∃ S : Set (Set Cantor), Family S ∧ color Comp S = r := by
  obtain ⟨a,inj,good,edges⟩ := chains r
  obtain ⟨hc,hi,eq⟩ := sizes r inj edges
  refine ⟨range a,⟨hc,hi,?_⟩,eq⟩
  rintro _ ⟨i,rfl⟩
  exact good i

/-- A Borel function of enumerations, extensional in the represented family,
realizing every real on its genuine domain. -/
theorem countable_readout :
    MeasurableSet {b | Valid b} ∧ Measurable readout ∧
    (∀ b c, rows b = rows c → readout b = readout c) ∧
    (∀ b, Valid b → Family (rows b)) ∧
    Continuous encode ∧ (∀ r : Cantor, Valid (encode r) ∧ readout (encode r) = r) :=
  ⟨valid_borel,readout_borel,fun _ _ => readout_independent,fun _ => rows_family,
    continuous_encode,section_spec⟩

variable {Y : Type u} {R : Y → Y → Prop}

/-- The precise induced graph conclusion needed from a further copy in D.
Both directions of the edge equivalence are essential. -/
def Induces (R : Y → Y → Prop) (D : Set Y) : Prop :=
  ∃ e : X → Y, Injective e ∧ range e ⊆ D ∧
    ∀ s t : X, R (e s) (e t) ↔ Comp s.val t.val

def FullOn (c : Set Y → Cantor) (D : Set Y) : Prop :=
  ∀ r : Cantor, ∃ S : Set Y, S ⊆ D ∧ S.Countable ∧ S.Infinite ∧ c S = r

/-- Once the graph copy is given, no edges in the rest of the host interfere. -/
theorem induced_full {D : Set Y} (h : Induces R D) : FullOn (color R) D := by
  obtain ⟨e,inj,sub,cmp⟩ := h
  intro r
  obtain ⟨a,ha,good,edges⟩ := chains r
  let t (i : Idx r) : X := ⟨a i,good i⟩
  have it : Injective t := fun _ _ he => ha (congrArg Subtype.val he)
  have rr (i j : Idx r) : R ((e ∘ t) i) ((e ∘ t) j) ↔ i ≠ j ∧ i.1 = j.1 :=
    (cmp _ _).trans (edges i j)
  refine ⟨range (e ∘ t),?_,sizes r (inj.comp it) rr⟩
  rintro _ ⟨i,rfl⟩
  exact sub (mem_range_self (t i))

/-- Even restricting all vertices to the image of any injected copy of Cantor
space leaves every color available. -/
theorem pool_full (e : Cantor → Cantor) (h : Injective e) :
    FullOn (color Comp) {s | s.Countable ∧ s.Infinite ∧ s ⊆ range e} := by
  apply induced_full
  let g (s : X) := e '' s.val
  have ig : Injective g := fun _ _ he => Subtype.ext (image_injective.mpr h he)
  refine ⟨g,ig,?_,?_⟩
  · rintro _ ⟨s,rfl⟩
    exact ⟨s.property.1.image _,s.property.2.image h.injOn,image_subset_range _ _⟩
  · intro s t
    unfold Comp
    have he : g s ≠ g t ↔ s.val ≠ t.val :=
      not_congr (ig.eq_iff.trans Subtype.ext_iff)
    exact and_congr he (or_congr (image_subset_image_iff h) (image_subset_image_iff h))

/-- A fixed coloring works simultaneously on every subset containing a
comparability copy. Borelness is on representatives of Y. -/
theorem transfer {B : Type v} [MeasurableSpace B] (q : B → Y)
    (eq : MeasurableSet {p : B × B | q p.1 = q p.2})
    (ed : MeasurableSet {p : B × B | R (q p.1) (q p.2)}) :
    Measurable (fun b : ℕ → B => color R (range (q ∘ b))) ∧
    ∀ D : Set Y, Induces R D → FullOn (color R) D := by
  refine ⟨?_,fun _ => induced_full⟩
  have he (b : ℕ → B) : listed q univ b = range (q ∘ b) := by
    ext x
    simp only [listed,mem_ofPred_eq,mem_univ,true_and,mem_range,comp_apply]
  simpa only [he] using color_borel eq ed MeasurableSet.univ

/-- Transport to a surjective image, independent of any measurability requirement
on the new target. This is the composition argument in the AD clause. -/
theorem onto_image {Z : Type v} {c : Set Y → Cantor} {D : Set Y}
    (full : FullOn c D) {π : Cantor → Z} (sur : Surjective π) (z : Z) :
    ∃ S : Set Y, S ⊆ D ∧ S.Countable ∧ S.Infinite ∧ π (c S) = z := by
  obtain ⟨r,rfl⟩ := sur z
  obtain ⟨S,sub,hc,hi,eq⟩ := full r
  exact ⟨S,sub,hc,hi,congrArg π eq⟩

/-- X itself is a surjective image of Cantor space. Interleave an infinite
enumeration into a real and give finite ranges a fixed infinite default. -/
theorem cantor_onto_X : ∃ π : Cantor → X, Surjective π := by
  let decode (r : Cantor) (n : ℕ) : Cantor := fun i => r (Nat.pair n i)
  let defaultX : X := ⟨pool 0,pool_countable 0,pool_infinite 0⟩
  let π (r : Cantor) : X := if h : (range (decode r)).Infinite then
      ⟨range (decode r),countable_range _,h⟩ else defaultX
  refine ⟨π,?_⟩
  intro x
  obtain ⟨t,ht⟩ := x.property.1.exists_eq_range x.property.2.nonempty
  let r : Cantor := fun m => t (Nat.unpair m).1 (Nat.unpair m).2
  have hr : decode r = t := by
    funext n i
    simp [decode,r]
  have h : (range (decode r)).Infinite := by
    rw [hr,← ht]
    exact x.property.2
  refine ⟨r,Subtype.ext ?_⟩
  simp only [π,dite_eq_left h,hr,← ht]

end InvariantsUniversality.CountArity
#check InvariantsUniversality.CountArity.rooted_iff
#check InvariantsUniversality.CountArity.bit_test
#check InvariantsUniversality.CountArity.reindex
#check InvariantsUniversality.CountArity.chain_subset_iff
#check InvariantsUniversality.CountArity.hasSize_iff_width
#check InvariantsUniversality.CountArity.literal
#check InvariantsUniversality.CountArity.countable_readout
#check InvariantsUniversality.CountArity.transfer
#print axioms InvariantsUniversality.CountArity.comp_symm
#print axioms InvariantsUniversality.CountArity.comp_irrefl
#print axioms InvariantsUniversality.CountArity.component_iff
#print axioms InvariantsUniversality.CountArity.component_list
#print axioms InvariantsUniversality.CountArity.rooted_iff
#print axioms InvariantsUniversality.CountArity.size_iff_rooted
#print axioms InvariantsUniversality.CountArity.walk_borel
#print axioms InvariantsUniversality.CountArity.rooted_borel
#print axioms InvariantsUniversality.CountArity.size_borel
#print axioms InvariantsUniversality.CountArity.color_borel
#print axioms InvariantsUniversality.CountArity.tag_closed_embedding
#print axioms InvariantsUniversality.CountArity.read_countable
#print axioms InvariantsUniversality.CountArity.exists_read
#print axioms InvariantsUniversality.CountArity.subset_borel
#print axioms InvariantsUniversality.CountArity.eq_borel
#print axioms InvariantsUniversality.CountArity.comp_borel
#print axioms InvariantsUniversality.CountArity.read_infinite
#print axioms InvariantsUniversality.CountArity.valid_borel
#print axioms InvariantsUniversality.CountArity.rows_family
#print axioms InvariantsUniversality.CountArity.rows_present
#print axioms InvariantsUniversality.CountArity.bit_test
#print axioms InvariantsUniversality.CountArity.rooted_comparison_borel
#print axioms InvariantsUniversality.CountArity.readout_borel
#print axioms InvariantsUniversality.CountArity.readout_independent
#print axioms InvariantsUniversality.CountArity.reindex
#print axioms InvariantsUniversality.CountArity.pool_disjoint
#print axioms InvariantsUniversality.CountArity.pool_countable
#print axioms InvariantsUniversality.CountArity.pool_infinite
#print axioms InvariantsUniversality.CountArity.chain_infinite
#print axioms InvariantsUniversality.CountArity.chain_subset_iff
#print axioms InvariantsUniversality.CountArity.model_spec
#print axioms InvariantsUniversality.CountArity.component_eq_block
#print axioms InvariantsUniversality.CountArity.hasSize_iff_width
#print axioms InvariantsUniversality.CountArity.odd_width_iff
#print axioms InvariantsUniversality.CountArity.sizes
#print axioms InvariantsUniversality.CountArity.continuous_encode
#print axioms InvariantsUniversality.CountArity.rows_encode
#print axioms InvariantsUniversality.CountArity.section_spec
#print axioms InvariantsUniversality.CountArity.literal
#print axioms InvariantsUniversality.CountArity.countable_readout
#print axioms InvariantsUniversality.CountArity.induced_full
#print axioms InvariantsUniversality.CountArity.pool_full
#print axioms InvariantsUniversality.CountArity.transfer
#print axioms InvariantsUniversality.CountArity.onto_image
#print axioms InvariantsUniversality.CountArity.cantor_onto_X
