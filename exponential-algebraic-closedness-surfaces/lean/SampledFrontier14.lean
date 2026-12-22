module
public import CompactFrontier14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Block
variable {S:Type}
theorem cross_frontier {A D : Set ℝ} (hd:IsPreconnected D) {p n:ℝ} (hp:p∈D) (hn:n∈D)
    (yes:p∈A) (no:n∉A) : (D ∩ frontier A).Nonempty := by
  by_contra! empty
  have sub : D ⊆ interior A ∪ interior Aᶜ := by
    intro z hz
    by_contra h
    have bf : z∈frontier A := by
      by_contra hh;exact h ((show (frontier A)ᶜ=interior A∪interior Aᶜ from compl_frontier_eq_union_interior) ▸ hh)
    have hit : z∈D ∩ frontier A := ⟨hz,bf⟩
    rw [empty] at hit;exact hit
  have d : Disjoint (interior A) (interior Aᶜ) := disjoint_compl_right.mono interior_subset interior_subset
  rcases hd.subset_or_subset isOpen_interior isOpen_interior d sub with l|r
  · exact no (interior_subset (l hn))
  exact interior_subset (r hp) yes

/-- A uniform bound on the number of boundary points is preserved under
pointwise approximation on arbitrary finite tests. Neither convergence
at a prespecified rate nor monotonicity of the approximants is required. -/
theorem sampled_frontier {A:Set ℝ} {K:ℕ}
    (h : ∀s:Finset ℝ,∃B:Set ℝ,Size (·∈frontier B) K ∧ ∀t∈s,t∈A ↔ t∈B) :
    Size (·∈frontier A) K := by
  classical
  intro s hs
  obtain ⟨U,op,sep⟩:=s.finite_toSet.t2_separation
  have cell (t:↥s) : ∃l u,t.val∈Ioo l u ∧ Ioo l u⊆U t :=
    mem_nhds_iff_exists_Ioo_subset.mp ((op t).2.mem_nhds (op t).1)
  choose l u hl hU using cell
  have pair (t:↥s) : (Ioo (l t) (u t)∩A).Nonempty ∧ (Ioo (l t) (u t)∩Aᶜ).Nonempty := by
    have ht := hs t.val t.property
    rw [frontier_eq_closure_inter_closure] at ht
    let V:=Ioo (l t) (u t)
    have v : V∈𝓝 t.val := Ioo_mem_nhds (hl t).1 (hl t).2
    exact ⟨mem_closure_iff_nhds.mp ht.1 V v,mem_closure_iff_nhds.mp ht.2 V v⟩
  choose p hp using fun t=>(pair t).1;choose n hn using fun t=>(pair t).2
  let S₀:=Finset.univ.image p∪Finset.univ.image n
  obtain ⟨B,hB,agree⟩:=h S₀
  have witness (t:↥s) : (Ioo (l t) (u t) ∩ frontier B).Nonempty := by
    apply cross_frontier isPreconnected_Ioo (hp t).1 (hn t).1
    · exact (agree _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t,Finset.mem_univ _,rfl⟩))).mp (hp t).2
    exact fun ht=>(hn t).2 ((agree _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t,Finset.mem_univ _,rfl⟩))).mpr ht)
  choose w hw using witness
  have inj : Function.Injective w := by
    intro i j e;by_contra ij
    have dis := sep i.property j.property (fun h=>ij (Subtype.ext h))
    exact (Set.disjoint_left.mp dis) (hU i (hw i).1) (e ▸ hU j (hw j).1)
  have bound:=hB (Finset.univ.image w) (by rintro t ht;obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp ht;exact (hw i).2)
  simpa only [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_coe] using bound
theorem regular_off_frontier {A:Set ℝ} {t:ℝ} (ht:t∉frontier A) : ∀ᶠ y in 𝓝 t,y∈A↔t∈A := by
  have h : t∈interior A ∪ interior Aᶜ := by rwa [←compl_frontier_eq_union_interior]
  rcases h with p|n
  · exact (show ∀ᶠy in 𝓝 t,y∈A from mem_interior_iff_mem_nhds.mp p).mono fun _ hy=>iff_of_true hy (interior_subset p)
  exact (show ∀ᶠy in 𝓝 t,y∈Aᶜ from mem_interior_iff_mem_nhds.mp n).mono fun _ hy=>iff_of_false hy (interior_subset n)
theorem boundary_from_size {P:S×ℝ→Prop} {K} (h:∀x,Size (·∈frontier {t|P (x,t)}) K) : BoundaryFinite P := by
  classical
  refine ⟨K,fun x=>?_⟩;let T:=(finiteOfSize (h x)).toFinset
  refine ⟨T,h x T (by simp [T]),fun t ht=>regular_off_frontier (A:={t|P (x,t)}) (by simpa [T] using ht)⟩
end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Block
