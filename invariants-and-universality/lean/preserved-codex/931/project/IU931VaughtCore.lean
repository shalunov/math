import IU931VaughtDefs

/-! The orbitwise residual set used to realize the Vaught topology as
a continuous open image. Nonmeagerness in every identity neighborhood
suffices, so no complement closure of the given basis is needed. -/

namespace InvariantsUniversality.ProductsAndOrbit931
open Set TopologicalSpace MeasureTheory Filter Function

universe u w

def vCore (G : Type w) [Group G] [TopologicalSpace G] [PolishSpace G]
    {X : Type u} [MulAction G X] (B : Set (Set X)) : Set X :=
  {x | ∀ A ∈ B, ∀ W ∈ countableBasis G, (1 : G) ∈ W → x ∈ A → x ∈ vaught A W}

variable {G : Type w} [Group G] [TopologicalSpace G] [PolishSpace G]
    {X : Type u} [t : TopologicalSpace X] [MulAction G X] {B : Set (Set X)}

theorem vCore_gdelta (cB : B.Countable) (cl : ∀ A ∈ B, IsClopen A)
    (vc : ∀ A ∈ B, ∀ W ∈ countableBasis G, IsClopen (vaught A W)) :
    IsGδ (vCore G B) := by
  let D := {W ∈ countableBasis G | (1 : G) ∈ W}
  have cD : D.Countable := (countable_countableBasis G).mono fun _ h => h.1
  have eq : vCore G B = ⋂ A ∈ B, ⋂ W ∈ D, (Aᶜ ∪ vaught A W) := by
    ext x
    simp only [mem_iInter, mem_union, mem_compl_iff]
    constructor
    · intro hx A hA W hW
      exact or_iff_not_imp_left.mpr fun hn => hx A hA W hW.1 hW.2 (not_not.mp hn)
    · intro hx A hA W hW h1 h
      exact (hx A hA W ⟨hW, h1⟩).resolve_left (not_not.mpr h)
  rw [eq]
  exact IsGδ.biInter cB fun A hA => IsGδ.biInter_of_isOpen cD fun W hW =>
    (cl A hA).isClosed.isOpen_compl.union (vc A hA W hW.1).isOpen

theorem vTopology_continuous_id
    (vc : ∀ A ∈ B, ∀ W ∈ countableBasis G, IsClopen (vaught A W)) :
    @Continuous X X t (vTopology G B) id := by
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨A, hA, W, hW, rfl⟩
  exact (vc A hA W hW).isOpen

/-- Once Hausdorffness is available, Lusin–Souslin for the identity
identifies the two Borel structures. -/
theorem vTopology_borel [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (vc : ∀ A ∈ B, ∀ W ∈ countableBasis G, IsClopen (vaught A W))
    (sep : @T2Space X (vTopology G B)) :
    @BorelSpace X (vTopology G B) ‹MeasurableSpace X› := by
  have emb := @Continuous.measurableEmbedding X X (@borel X (vTopology G B))
    (vTopology G B) sep id (@BorelSpace.mk X (vTopology G B) (@borel X (vTopology G B)) rfl) t _ _ _
    (vTopology_continuous_id vc) injective_id
  refine @BorelSpace.mk X (vTopology G B) _ ?_
  apply le_antisymm
  · intro A hA
    have m := (@MeasurableEmbedding.measurableSet_image X X A _
      (@borel X (vTopology G B)) id emb).mpr hA
    rwa [image_id] at m
  · intro A hA
    exact @MeasurableEmbedding.measurable X X _ (@borel X (vTopology G B)) id emb A hA

variable [IsTopologicalGroup G]

omit t in
private theorem vCore_translate {A : Set X} {W : Set G} {g : G} {x : X}
    (hx : x ∈ vCore G B) (hA : A ∈ B) (ha : x ∈ A)
    (ho : IsOpen W) (hg : g⁻¹ ∈ W) : g • x ∈ vaught A W := by
  have h1 : (1 : G) ∈ (fun s : G => s * g⁻¹) ⁻¹' W := by
    simpa using hg
  obtain ⟨P, bP, hp, sub⟩ := (isBasis_countableBasis G).exists_subset_of_mem_open
    h1 (ho.preimage (continuous_id.mul_const g⁻¹))
  intro hm
  apply hx A hA P bP hp ha
  refine (hm.preimage_of_isOpenMap (continuous_id.mul_const g⁻¹)
    (isOpenMap_mul_right g⁻¹)).mono ?_
  rintro s ⟨hs, hsP⟩
  refine ⟨?_, sub hsP⟩
  change (s * g⁻¹) • (g • x) ∈ A
  rwa [← mul_smul, inv_mul_cancel_right]

variable [MeasurableSpace G] [BorelSpace G] [MeasurableSpace X] [BorelSpace X]

/-- For every x, comeagerly many group elements send x into the core. -/
theorem vCore_residual (cB : B.Countable) (cl : ∀ A ∈ B, IsClopen A)
    (act : Measurable (fun p : G × X => p.1 • p.2)) (x : X) :
    ∀ᶠ g in residual G, g • x ∈ vCore G B := by
  apply (eventually_countable_ball cB).mpr
  intro A hA
  let S := {s : G | s • x ∈ A}
  have mS : MeasurableSet S := (cl A hA).isOpen.measurableSet.preimage
    (act.comp measurable_prodMk_right)
  obtain ⟨U, ho, he⟩ := mS.baireMeasurableSet.residualEq_isOpen
  have hbad : IsMeagre (Sᶜ ∩ U) :=
    (eventuallyEqSet_iff.mp he).mono fun _ h h' => h'.1 (h.mpr h'.2)
  refine (eventuallyEqSet_iff.mp he).mono ?_
  intro g hg W bW h1 ha hm
  let V := (fun s : G => s * g) ⁻¹' U
  have hV : IsOpen V := ho.preimage (continuous_id.mul_const g)
  have hV1 : (1 : G) ∈ V := by
    change (1 : G) * g ∈ U
    rw [one_mul]
    exact hg.mp ha
  apply not_isMeagre_of_isOpen (hV.inter ((isBasis_countableBasis G).isOpen bW)) ⟨1, hV1, h1⟩
  refine ((hbad.preimage_of_isOpenMap (continuous_id.mul_const g)
    (isOpenMap_mul_right g)).union hm).mono ?_
  rintro s ⟨hs, hsW⟩
  by_cases hsA : s • (g • x) ∈ A
  · exact Or.inr ⟨hsA, hsW⟩
  · refine Or.inl ⟨?_, hs⟩
    change (s * g) • x ∉ A
    rwa [mul_smul]

/-- A continuous open presentation of the Vaught topology by the product
of the group with the Gδ core in the original topology. -/
theorem vCore_map (cB : B.Countable) (bB : IsTopologicalBasis B)
    (cl : ∀ A ∈ B, IsClopen A)
    (vc : ∀ A ∈ B, ∀ W ∈ countableBasis G, IsClopen (vaught A W))
    (act : Measurable (fun p : G × X => p.1 • p.2))
    (ca : @ContinuousSMul G X _ _ (vTopology G B)) :
    IsGδ (vCore G B) ∧
      @Continuous (G × vCore G B) X _ (vTopology G B) (fun p => p.1 • p.2.val) ∧
      @IsOpenMap (G × vCore G B) X _ (vTopology G B) (fun p => p.1 • p.2.val) ∧
      Surjective (fun p : G × vCore G B => p.1 • p.2.val) := by
  have res := vCore_residual cB cl act
  refine ⟨vCore_gdelta cB cl vc, ?_, ?_, ?_⟩
  · exact @Continuous.smul G X (G × vCore G B) _ (vTopology G B) _ _ ca
      Prod.fst (fun p => p.2.val) continuous_fst
      (@Continuous.comp (G × vCore G B) X X _ t (vTopology G B) (fun p => p.2.val) id
        (vTopology_continuous_id vc) (continuous_subtype_val.comp continuous_snd))
  · intro D hD
    apply (@isOpen_iff_forall_mem_open X (vTopology G B) _).mpr
    rintro _ ⟨⟨g, x⟩, hx, rfl⟩
    obtain ⟨U, L, oU, oL, hu, hl, sub⟩ := isOpen_prod_iff.mp hD g x hx
    obtain ⟨L', oL', rfl⟩ := isOpen_induced_iff.mp oL
    obtain ⟨A, hA, hxa, subA⟩ := bB.exists_subset_of_mem_open (show x.val ∈ L' from hl) oL'
    have hginv : g⁻¹ ∈ (fun k : G => k⁻¹) ⁻¹' U := by simpa using hu
    obtain ⟨W, hW, hw, subW⟩ := (isBasis_countableBasis G).exists_subset_of_mem_open
      hginv (oU.preimage continuous_inv)
    refine ⟨vaught A W, ?_, isOpen_generateFrom_of_mem ⟨A, hA, W, hW, rfl⟩,
      vCore_translate x.property hA hxa ((isBasis_countableBasis G).isOpen hW) hw⟩
    intro y hy
    have hit : ∃ k : G, k • y ∈ A ∧ k ∈ W ∧ k • y ∈ vCore G B := by
      by_contra hn
      apply hy
      exact (res y).mono fun k hk h => hn ⟨k, h.1, h.2, hk⟩
    obtain ⟨k, hk, hkw, hkc⟩ := hit
    exact ⟨(k⁻¹, ⟨k • y, hkc⟩), sub ⟨subW hkw, subA hk⟩, inv_smul_smul k y⟩
  · intro y
    obtain ⟨g, hg⟩ := (dense_of_mem_residual (s := {g : G | g • y ∈ vCore G B}) (res y)).nonempty
    exact ⟨(g⁻¹, ⟨g • y, hg⟩), inv_smul_smul g y⟩

end InvariantsUniversality.ProductsAndOrbit931
