module
public import PfaffIsolated14
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Lift14
variable {d:ℕ}
theorem persist_well (E : Space d→ℝ) (hE:Differentiable ℝ E)
    {W:Set (Space d)} (cp:IsCompact W) {x:Space d} (mem:x∈W) (gap:∀z∈W \ interior W,E x<E z) :
    ∀ᶠ a in 𝓝 (0:Space d),∃z∈W,grad E z=a := by
  have hc := tilt_cont E hE.continuous
  have stable : ∀ᶠ a in 𝓝 (0:Space d),∀z∈W \ interior W,tilt E a x<tilt E a z := by
    apply (cp.diff isOpen_interior).eventually_forall_of_forall_eventually
    intro z hz
    have h1 : Continuous (fun p : Space d×Space d=>tilt E p.1 x) := hc.comp (continuous_fst.prodMk continuous_const)
    exact (isOpen_lt h1 hc).mem_nhds (by simpa [tilt] using gap z hz)
  filter_upwards [stable] with a ha
  have hv : Continuous (tilt E a) := hc.comp (continuous_const.prodMk continuous_id)
  obtain ⟨z,hz,lo⟩:=cp.exists_isMinOn ⟨x,mem⟩ hv.continuousOn
  have hin : z∈interior W := by by_contra h;exact (not_lt_of_ge (lo mem)) (ha _ ⟨hz,h⟩)
  exact ⟨z,hz,tilt_min_grad E a z (hE z) (lo.isLocalMin (mem_interior_iff_mem_nhds.mp hin))⟩

/-- Finitely many distinct components of even a wildly disconnected compact
zero set can be placed in different compact wells with zero-free frontiers. -/
theorem separate_wells {Z:Set (Space d)} (cp:IsCompact Z) {J:Type} [Fintype J]
    (x:J→Z) (separate:Function.Injective (fun j=>ConnectedComponents.mk (x j))) :
    ∃W:J→Set (Space d),(∀j,IsCompact (W j) ∧ (x j).val∈W j ∧ ∀z∈(W j) \ interior (W j),z∉Z) ∧ Pairwise (fun i j=>Disjoint (W i) (W j)) := by
  classical
  letI : CompactSpace Z := isCompact_iff_compactSpace.mp cp
  let loc:=fun j=>ConnectedComponents.mk (x j)
  obtain ⟨O,oo,apart⟩ := (Set.finite_range loc).t2_separation
  choose U closed incl sub using fun j:J=>exists_isClopen_mem_of_isOpen (oo (loc j)).2 (oo (loc j)).1
  let T (j:J) := ConnectedComponents.mk ⁻¹' U j
  have cl (j) : IsClopen (T j) := (closed j).preimage ConnectedComponents.continuous_coe
  have td {i j:J} (ne:i≠j) : Disjoint (T i) (T j) :=
    ((apart (mem_range_self _) (mem_range_self _) (fun h=>ne (separate h))).mono (sub i) (sub j)).preimage _
  let A (j:J) := Subtype.val '' T j
  let C (j:J) := Subtype.val '' (T j)ᶜ
  have ac (j) : IsCompact (A j) := (cl j).isClosed.isCompact.image continuous_subtype_val
  have cc (j) : IsClosed (C j) := ((cl j).compl.isClosed.isCompact.image continuous_subtype_val).isClosed
  have sep (j) : Disjoint (A j) (C j) := by
    apply Set.disjoint_left.mpr;rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,eq⟩
    exact hw (Subtype.val_injective eq ▸ hz)
  choose eps pe du using fun j=>(sep j).exists_cthickenings (ac j) (cc j)
  have small : ∀ᶠ r in 𝓝[>] (0:ℝ),∀j,r<eps j := by
    apply eventually_all.mpr;intro j;exact (eventually_lt_nhds (pe j)).filter_mono nhdsWithin_le_nhds
  obtain ⟨r,le,pr⟩ := (small.and self_mem_nhdsWithin).exists
  let W (j:J) := cthickening r (A j)
  have d (j) : Disjoint (W j) (cthickening r (C j)) := (du j).mono (cthickening_mono (le j).le _) (cthickening_mono (le j).le _)
  have inA (j) : (x j).val∈A j := ⟨x j,incl j,rfl⟩
  refine ⟨W,fun j=>⟨(ac j).cthickening,self_subset_cthickening _ (inA j),?_⟩,?_⟩
  · rintro z ⟨w,outside⟩ hz
    let v:Z:=⟨z,hz⟩
    by_cases h:v∈T j
    · exact outside (thickening_subset_interior_cthickening _ _ (self_subset_thickening pr _ ⟨v,h,rfl⟩))
    exact Set.disjoint_left.mp (d j) w (self_subset_cthickening _ ⟨v,h,rfl⟩)
  intro i j ne;apply (d i).mono_right (cthickening_subset_of_subset _ ?_)
  rintro z ⟨v,h,rfl⟩
  exact ⟨v,fun hi=>Set.disjoint_left.mp (td ne) hi h,rfl⟩

theorem component_of_regular (E : Space d→ℝ) (hE:Differentiable ℝ E) (hg:Differentiable ℝ (grad E))
    {K} (count : ∀a,Size (fun z=>grad E z=a ∧ (fderiv ℝ (grad E) z).det≠0) K) (pos:∀x,0≤E x)
    (cp:IsCompact {x|E x=0}) : Size (component {x|E x=0}) K := by
  classical
  let Z: Set (Space d):={x|E x=0}
  intro s hs
  choose x mem eq using fun j:s=>hs j.val j.prop
  let loc (j:s):Z:=⟨x j,mem j⟩
  have inj : Function.Injective (fun j=>ConnectedComponents.mk (loc j)) := by
    intro i j e
    apply Subtype.ext
    rw [eq i,eq j,connectedComponentIn_eq_image (mem i),connectedComponentIn_eq_image (mem j)]
    exact congrArg (fun C:Set Z=>Subtype.val '' C) (ConnectedComponents.coe_eq_coe.mp e)
  obtain ⟨W,props,apart⟩:=separate_wells cp loc inj
  have each (j:s):∀ᶠ a in 𝓝 (0:Space d),∃z∈W j,grad E z=a :=
    persist_well E hE (props j).1 (props j).2.1 (fun z hz=>by
      rw [show E (loc j).val=0 from mem j]
      exact lt_of_le_of_ne (pos z) (fun h=>(props j).2.2 _ hz h.symm))
  obtain ⟨a,regular,allz⟩:=((frequent_regular (grad E) hg 0).and_eventually (eventually_all.mpr each)).exists
  choose z memz hit using allz
  have zi:Function.Injective z := by
    intro i j h;by_contra ne;exact Set.disjoint_left.mp (apart ne) (memz i) (h ▸ memz j)
  have bound:=count a (Finset.univ.image z) (by
    intro w hw;obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hw;exact ⟨hit i,regular _ (hit i)⟩)
  simpa [Finset.card_image_of_injective _ zi] using bound
end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Lift14
end
