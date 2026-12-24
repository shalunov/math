import IUPrimeExtensionUniversalRanks

open Set Function Filter MeasureTheory Topology TopologicalSpace
open scoped Classical Topology
namespace InvariantsUniversality.CountableNovikov
open PrimeExtension

def finiteOneTail (N : ℕ) : Set Cantor := {b | ∀ n≥N,b n=false}

def eventuallyZero : Set Cantor := ⋃ N,finiteOneTail N

theorem eventuallyZero_dense : Dense eventuallyZero := by
  apply dense_iff_inter_open.mpr
  rintro U oU ⟨x,hx⟩
  obtain ⟨_,⟨z,n,rfl⟩,_,sub⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ=>Bool)).exists_subset_of_mem_open hx oU
  let b := BitRealizer.prefixCenter n (wordRead n z)
  have bp : b∈PiNat.cylinder z n := by
    rw [← BitRealizer.prefixCenter_cylinder n z]
    exact PiNat.mem_cylinder_iff_eq.mpr rfl
  refine ⟨b,sub bp,mem_iUnion.mpr ⟨n,?_⟩⟩
  intro i hi
  simp [b,BitRealizer.prefixCenter,not_lt_of_ge hi]

theorem finiteOneTail_closed (N : ℕ) : IsClosed (finiteOneTail N) := by
  have eq : finiteOneTail N =
      ⋂ (i : ℕ) (_ : N ≤ i),(fun b : Cantor=>b i) ⁻¹' {false} := by
    ext b
    simp [finiteOneTail]
  rw [eq]
  exact isClosed_iInter (fun i=>isClosed_iInter (fun _=>
    isClosed_singleton.preimage (continuous_apply i)))

theorem finiteOneTail_compl_dense (N : ℕ) : Dense ((finiteOneTail N)ᶜ) := by
  apply dense_iff_inter_open.mpr
  rintro U oU ⟨x,hx⟩
  obtain ⟨_,⟨z,n,rfl⟩,_,sub⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ=>Bool)).exists_subset_of_mem_open hx oU
  let b : Cantor := fun i=>if i<n then z i else true
  have bp : b∈PiNat.cylinder z n := by
    apply PiNat.mem_cylinder_iff_eq.mpr
    apply PiNat.mem_cylinder_iff_eq.mp
    intro i hi
    simp [b,hi]
  refine ⟨b,sub bp,?_⟩
  intro h
  have h' := h (max N n) (le_max_left _ _)
  simp [b,not_lt_of_ge (le_max_right N n)] at h'

/-- The concrete Hurewicz obstruction used by Saint-Raymond: a Cantor
test with a dense eventually-zero set cannot have its complement
exhausted by actual compact subsets. -/
theorem eventuallyZero_compl_not_sigmaCompact : ¬ IsSigmaCompact eventuallyZeroᶜ := by
  rintro ⟨K,cK,eK⟩
  have sub (n : ℕ) : K n⊆eventuallyZeroᶜ := by rw [← eK]; exact subset_iUnion K n
  have dK (n : ℕ) : Dense (K n)ᶜ := eventuallyZero_dense.mono (fun _ h h' => sub n h' h)
  have c (n : ℕ) : IsClosed (K n∪finiteOneTail n) := (cK n).isClosed.union (finiteOneTail_closed n)
  have d (n : ℕ) : Dense ((K n∪finiteOneTail n)ᶜ) := by
    rw [compl_union]
    exact (dK n).inter_of_isOpen_right (finiteOneTail_compl_dense n) (finiteOneTail_closed n).isOpen_compl
  have const : Dense (⋂ n,(K n∪finiteOneTail n)ᶜ) := dense_iInter_of_isOpen
    (fun n=>(c n).isOpen_compl) d
  obtain ⟨b,h⟩ := const.nonempty
  have all (n : ℕ) : b∉K n ∧ b∉finiteOneTail n := by
    have h' := mem_iInter.mp h n
    exact ⟨fun hb=>h' (Or.inl hb),fun hb=>h' (Or.inr hb)⟩
  have nb : b∉eventuallyZero := by
    rintro hb
    obtain ⟨n,hn⟩ := mem_iUnion.mp hb
    exact (all n).2 hn
  have hb : b∈⋃ n,K n := eK.symm ▸ nb
  obtain ⟨n,hn⟩ := mem_iUnion.mp hb
  exact (all n).1 hn

/-- A same-fibre actual continuous Cantor classifier is enough. The
compact separators are ruled out at that specific parameter, not
merely on a generic set of parameters. -/
theorem no_sigmaCompact_separator_of_cantor_test
    {X : Type*} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {P Q : Set (X×Y)} {x : X} {h : Cantor→Y} (ch : Continuous h)
    (pos : ∀ b∉eventuallyZero,(x,h b)∈P)
    (neg : ∀ b∈eventuallyZero,(x,h b)∈Q)
    {S : Set Y} (sigma : IsSigmaCompact S) (inc : Prod.mk x ⁻¹' P ⊆ S)
    (dis : Disjoint S (Prod.mk x ⁻¹' Q)) : False := by
  have eq : h ⁻¹' S = eventuallyZeroᶜ := by
    ext b
    exact ⟨fun hb hz=>Set.disjoint_left.mp dis hb (neg b hz),fun hn=>inc (pos b hn)⟩
  apply eventuallyZero_compl_not_sigmaCompact
  rw [← eq]
  obtain ⟨K,cK,eK⟩ := sigma
  exact ⟨fun i=>h ⁻¹' K i,fun i=>((cK i).isClosed.preimage ch).isCompact,
    (preimage_iUnion.symm.trans (congrArg (fun T=>h ⁻¹' T) eK))⟩

end InvariantsUniversality.CountableNovikov
