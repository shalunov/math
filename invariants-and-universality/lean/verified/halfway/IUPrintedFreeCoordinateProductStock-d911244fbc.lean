import IUPrintedCompactProductFusionStock
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.Maps.Proper.Basic

namespace InvariantsUniversality.Chapter4.CompactRectangles
open Set Filter Function Topology TopologicalSpace MeasureTheory
open scoped Classical Topology
noncomputable section
universe u v w
set_option linter.unusedSectionVars false

local instance starTopology (A : Type*) : TopologicalSpace (Option A) := ⊥
local instance starDiscreteTopology (A : Type*) : DiscreteTopology (Option A) := ⟨rfl⟩

variable (A : ℕ→Type u)

abbrev FreeCubeSpace := ∀ i, A i
abbrev FreeCubeParameters := ∀ i, Option (A i)

def finiteAlphabetCube (s : FreeCubeParameters A) : Set (FreeCubeSpace A) :=
  {y | ∀ i,s i=none ∨ s i=some (y i)}

def FiniteAlphabetGenericCubes [∀ i, MeasurableSpace (A i)]
    (F : Chapter1.Relation (FreeCubeSpace A)) : Prop :=
  ∀ᵇ s : FreeCubeParameters A,
    Chapter1.Reduces F (Chapter1.restrictRel F (finiteAlphabetCube A s))

variable [∀ i, TopologicalSpace (A i)] [∀ i, DiscreteTopology (A i)]
variable [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]

theorem freeCube_membership_closed :
    IsClosed {p : FreeCubeParameters A×FreeCubeSpace A | p.2∈finiteAlphabetCube A p.1} := by
  have he : {p : FreeCubeParameters A×FreeCubeSpace A | p.2∈finiteAlphabetCube A p.1} =
      ⋂ i,{p : FreeCubeParameters A×FreeCubeSpace A | p.1 i=none ∨ p.1 i=some (p.2 i)} := by
    ext p
    simp [finiteAlphabetCube]
  rw [he]
  apply isClosed_iInter
  intro i
  have l : Continuous (fun p : FreeCubeParameters A×FreeCubeSpace A=>p.1 i) :=
    (continuous_apply i).comp continuous_fst
  have r : Continuous (fun p : FreeCubeParameters A×FreeCubeSpace A=>some (p.2 i)) :=
    (continuous_of_discreteTopology : Continuous (@some (A i))).comp ((continuous_apply i).comp continuous_snd)
  exact (isClosed_eq l continuous_const).union (isClosed_eq l r)

theorem finiteAlphabetCube_compact (s : FreeCubeParameters A) : IsCompact (finiteAlphabetCube A s) := by
  have h : IsClosed (finiteAlphabetCube A s) :=
    (freeCube_membership_closed A).preimage (continuous_const.prodMk continuous_id)
  exact h.isCompact

theorem finiteAlphabetCube_test_open {U : Set (FreeCubeSpace A)} (oU : IsOpen U) :
    IsOpen {s : FreeCubeParameters A | finiteAlphabetCube A s⊆U} := by
  rw [←isClosed_compl_iff]
  let T : Set (FreeCubeParameters A×FreeCubeSpace A) :=
    {p | p.2∈finiteAlphabetCube A p.1} ∩ Prod.snd ⁻¹' Uᶜ
  have hT : IsClosed T := (freeCube_membership_closed A).inter (oU.isClosed_compl.preimage continuous_snd)
  have he : Prod.fst '' T = {s : FreeCubeParameters A | finiteAlphabetCube A s⊆U}ᶜ := by
    ext s
    constructor
    · rintro ⟨⟨q,y⟩,⟨hy,hn⟩,rfl⟩ h
      exact hn (h hy)
    · intro hn
      obtain ⟨y,hy,hyU⟩ := Set.not_subset.mp hn
      exact ⟨(s,y),⟨hy,hyU⟩,rfl⟩
  rw [←he]
  exact isClosedMap_fst_of_compactSpace _ hT

theorem splicePrefix_fixed_isOpenMap (n : ℕ) (a : FreeCubeSpace A) :
    IsOpenMap (splicePrefix A n a) := by
  intro U hU
  apply isOpen_iff_forall_mem_open.mpr
  rintro z ⟨x,hx,rfl⟩
  obtain ⟨I,V,oV,hV⟩ := isOpen_pi_iff.mp hU x hx
  let J := I.filter (fun i=>n ≤ i)
  let W : Set (FreeCubeSpace A) := (J : Set ℕ).pi V ∩ PiNat.cylinder a n
  have oW : IsOpen W :=
    (isOpen_set_pi J.finite_toSet (fun i hi=>(oV i (Finset.mem_filter.mp hi).1).1)).inter
      (PiNat.isOpen_cylinder A a n)
  have hW : splicePrefix A n a x∈W := by
    constructor
    · intro i hi
      have p := Finset.mem_filter.mp (show i∈J from hi)
      simpa [splicePrefix,not_lt.mpr p.2] using (oV i p.1).2
    · exact PiNat.mem_cylinder_iff.mpr fun i hi=>by simp [splicePrefix,hi]
  refine ⟨W,?_,oW,hW⟩
  intro w hw
  let y := splicePrefix A n x w
  have hy : y∈(I : Set ℕ).pi V := by
    intro i hi
    by_cases hh : i<n
    · simpa [y,splicePrefix,hh] using (oV i hi).2
    · have hm : i∈J := Finset.mem_filter.mpr ⟨hi,not_lt.mp hh⟩
      simpa [y,splicePrefix,hh] using hw.1 i hm
  refine ⟨y,hV hy,?_⟩
  funext i
  by_cases hi : i<n
  · simpa [splicePrefix,hi] using (PiNat.mem_cylinder_iff.mp hw.2 i hi).symm
  · simp [y,splicePrefix,hi]

theorem finiteAlphabetCube_test_dense {U : Set (FreeCubeSpace A)} (oU : IsOpen U) (dU : Dense U) :
    Dense {s : FreeCubeParameters A | finiteAlphabetCube A s⊆U} := by
  apply dense_iff_inter_open.mpr
  intro W oW hW
  obtain ⟨t,ht⟩ := hW
  obtain ⟨_,⟨p,n,rfl⟩,hp,hsub⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun i=>Option (A i))).exists_subset_of_mem_open ht oW
  let P := ∀ i : Fin n,A i
  let extend (a : P) (i : ℕ) : A i := if h : i<n then a ⟨i,h⟩ else Classical.choice inferInstance
  have c (a : P) : Continuous (splicePrefix A n (extend a)) :=
    (splicePrefix_continuous A n).comp (continuous_const.prodMk continuous_id)
  have hR : ∀ᵇ x : FreeCubeSpace A,∀ a : P,splicePrefix A n (extend a) x∈U :=
    eventually_countable_forall.mpr fun a=> residual_of_dense_open (oU.preimage (c a))
      (dU.preimage (splicePrefix_fixed_isOpenMap A n (extend a)))
  obtain ⟨x,hx⟩ := (dense_of_mem_residual hR).nonempty
  let s : FreeCubeParameters A := fun i=>if i<n then p i else some (x i)
  have hs : s∈PiNat.cylinder p n := PiNat.mem_cylinder_iff.mpr fun i hi=>by simp [s,hi]
  refine ⟨s,hsub hs,?_⟩
  intro y hy
  let a : P := fun i=>y i
  have eq : splicePrefix A n (extend a) x=y := by
    funext i
    by_cases hi : i<n
    · simp [splicePrefix,extend,a,hi]
    · have h := hy i
      simpa [s,hi,splicePrefix] using h
  exact eq ▸ hx a

#print axioms finiteAlphabetCube_test_open
#print axioms finiteAlphabetCube_test_dense

private theorem finiteAlphabetCylinder_closed (x : FreeCubeSpace A) (n : ℕ) :
    IsClosed (PiNat.cylinder x n) := by
  have he : PiNat.cylinder x n = ⋂ i : Fin n,{y : FreeCubeSpace A | y i=x i} := by
    ext y
    exact (PiNat.mem_cylinder_iff.trans
      ⟨fun h=>mem_iInter.mpr fun i=>h i i.isLt,fun h i hi=>mem_iInter.mp h ⟨i,hi⟩⟩)
  rw [he]
  exact isClosed_iInter fun i=>isClosed_eq (continuous_apply i.val) continuous_const

variable [∀ i,MeasurableSpace (A i)] [∀ i,BorelSpace (A i)]

/-- The one-factor step: build an actual nonempty compact star cube inside
the prescribed nonmeager Borel set without choosing its reduction
measurably as a function of the stars. -/
theorem generic_cubes_compact_carriers_nonmeager (F : Chapter1.Relation (FreeCubeSpace A))
    (hF : FiniteAlphabetGenericCubes A F) : CompactCarriersNonmeager F := by
  intro M mM nM
  obtain ⟨V,oV,vV,rV⟩ := nonmeager_borel_local_comeager M mM nM
  let _ : PolishSpace (FreeCubeSpace A) := inferInstance
  let _ : PolishSpace V := oV.polishSpace
  obtain ⟨x,hx⟩ := vV
  obtain ⟨_,⟨p,n,rfl⟩,hp,hsub⟩ :=
    (PiNat.isTopologicalBasis_cylinders A).exists_subset_of_mem_open hx oV
  let C := PiNat.cylinder p n
  have oC : IsOpen C := PiNat.isOpen_cylinder A p n
  have cC : IsClosed C := finiteAlphabetCylinder_closed A p n
  obtain ⟨G,hGM,gG,dG⟩ := mem_residual.mp rV
  obtain ⟨U,oU,rfl⟩ := gG.eq_iInter_nat
  let O (m : ℕ) := ((Subtype.val : V→FreeCubeSpace A) '' U m) ∪ Cᶜ
  have oO (m) : IsOpen (O m) := (oV.isOpenMap_subtype_val _ (oU m)).union cC.isOpen_compl
  have dO (m) : Dense (O m) := by
    apply dense_iff_inter_open.mpr
    intro W oW hW
    by_cases h : (W∩C).Nonempty
    · let J : Set V := Subtype.val ⁻¹' (W∩C)
      have oj : IsOpen J := (oW.inter oC).preimage continuous_subtype_val
      have nj : J.Nonempty := by
        obtain ⟨q,hq,hqC⟩ := h
        exact ⟨⟨q,hsub hqC⟩,hq,hqC⟩
      obtain ⟨z,hz,hu⟩ := (dG.mono (iInter_subset U m)).inter_open_nonempty J oj nj
      exact ⟨z.val,hz.1,Or.inl ⟨z,hu,rfl⟩⟩
    · obtain ⟨q,hq⟩ := hW
      exact ⟨q,hq,Or.inr fun hqC=>h ⟨q,hq,hqC⟩⟩
  have hO : ∀ᵇ s : FreeCubeParameters A,∀ m,finiteAlphabetCube A s⊆O m :=
    eventually_countable_forall.mpr fun m=> residual_of_dense_open
      (finiteAlphabetCube_test_open A (oO m)) (finiteAlphabetCube_test_dense A (oO m) (dO m))
  let u : FreeCubeParameters A := fun i=>some (p i)
  obtain ⟨s,hs,hT,hRed⟩ := (dense_of_mem_residual (hO.and hF)).inter_open_nonempty
    (PiNat.cylinder u n) (PiNat.isOpen_cylinder (fun i=>Option (A i)) u n)
    ⟨u,PiNat.mem_cylinder_iff.mpr fun _ _=>rfl⟩
  refine ⟨finiteAlphabetCube A s,finiteAlphabetCube_compact A s,fun y hy=>?_,hRed⟩
  have hyC : y∈C := PiNat.mem_cylinder_iff.mpr fun i hi=>by
    have eq := PiNat.mem_cylinder_iff.mp hs i hi
    have h := hy i
    rw [eq] at h
    simpa [u,eq_comm] using h
  let z : V := ⟨y,hsub hyC⟩
  have hU : z∈⋂ m,U m := mem_iInter.mpr fun m=>by
    rcases hT m hy with hh|he
    · obtain ⟨z',hz',eq⟩ := hh
      exact (Subtype.ext eq : z'=z) ▸ hz'
    · exact (he hyC).elim
  exact hGM hU

#print axioms generic_cubes_compact_carriers_nonmeager


section ExtraFactor
variable {Z : Type v} [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z] [Nonempty Z]
variable {I : Type w} [Countable I]
variable (alphabet : I → ℕ → Type u)
variable [∀ i k,TopologicalSpace (alphabet i k)] [∀ i k,DiscreteTopology (alphabet i k)]
variable [∀ i k,Fintype (alphabet i k)] [∀ i k,Nonempty (alphabet i k)]
variable [∀ i k,MeasurableSpace (alphabet i k)] [∀ i k,BorelSpace (alphabet i k)]

abbrev FreeProductY := ∀ i,FreeCubeSpace (alphabet i)
def freeCoordinateProductRelation (E : Chapter1.Relation Z)
    (F : ∀ i,Chapter1.Relation (FreeCubeSpace (alphabet i))) :
    Chapter1.Relation (Z×FreeProductY alphabet) := fun x y=>E x.1 y.1 ∧ ∀ i,F i (x.2 i) (y.2 i)

/-- Printed Theorem 4.6.5. The first factor need only carry its degree on
nonmeager Borel sets. The other factors have exact products of compact
carriers, so the full Borel rectangle is included in the given set. -/
theorem printed_free_coordinate_product_4_6_5
    (E : Chapter1.Relation Z)
    (hE : ∀ B : Set Z,MeasurableSet B → ¬IsMeagre B → Chapter1.Reduces E (Chapter1.restrictRel E B))
    (F : ∀ i,Chapter1.Relation (FreeCubeSpace (alphabet i)))
    (hF : ∀ i,FiniteAlphabetGenericCubes (alphabet i) (F i))
    (M : Set (Z×FreeProductY alphabet)) (mM : MeasurableSet M) (nM : ¬IsMeagre M) :
    ∃ (B : Set Z) (C : ∀ i, Set (FreeCubeSpace (alphabet i))),
      MeasurableSet B ∧ ¬IsMeagre B ∧
      (∀ i,IsCompact (C i) ∧ Chapter1.Reduces (F i) (Chapter1.restrictRel (F i) (C i))) ∧
      B ×ˢ Set.pi univ C ⊆ M ∧
      Chapter1.Reduces (freeCoordinateProductRelation alphabet E F)
        (Chapter1.restrictRel (freeCoordinateProductRelation alphabet E F) M) := by
  let Y (i : I) := FreeCubeSpace (alphabet i)
  have hFactor (i : I) : CompactRectangleProperty.{u} (F i) :=
    (compactRectangleProperty_iff_nonmeager (F i)).mpr
      (generic_cubes_compact_carriers_nonmeager (alphabet i) (F i) (hF i))
  have hProduct := printed_compact_rectangles_all_countable_4_6_6.{u,v,w} Y F hFactor
  obtain ⟨U,oU,nU,hU⟩ := nonmeager_borel_local_comeager M mM nM
  obtain ⟨⟨z,y⟩,hy⟩ := nU
  obtain ⟨W,V,oW,oV,hW,hV,hWV⟩ := isOpen_prod_iff.mp oU z y hy
  let _ : PolishSpace W := oW.polishSpace
  let _ : Nonempty W := ⟨⟨z,hW⟩⟩
  let g (x : W×V) : U := ⟨(x.1.val,x.2.val),hWV ⟨x.1.property,x.2.property⟩⟩
  let D : Set (W×V) := {x | (x.1.val,x.2.val)∈M}
  have mD : MeasurableSet D := ((measurable_subtype_coe.comp measurable_fst).prodMk
    (measurable_subtype_coe.comp measurable_snd)) mM
  have cg : Continuous g :=
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  have og : IsOpenMap g :=
    (oW.isOpenMap_subtype_val.prodMap oV.isOpenMap_subtype_val).subtype_mk _
  have rD : D∈residual (W×V) := tendsto_residual_of_isOpenMap cg og hU
  obtain ⟨K,_,kV,⟨_,C,eC,cC⟩,hSec⟩ := hProduct W V oV ⟨y,hV⟩ D mD rD
  obtain ⟨G,hG,gG,dG⟩ := mem_residual.mp hSec
  let B : Set Z := (Subtype.val : W→Z) '' G
  have mB : MeasurableSet B := (MeasurableEmbedding.subtype_coe oW.measurableSet).measurableSet_image'
    gG.measurableSet
  have nB : ¬IsMeagre B := by
    intro hn
    have hm := hn.preimage_of_isOpenMap continuous_subtype_val oW.isOpenMap_subtype_val
    have nr : G∈residual W := residual_of_dense_Gδ gG dG
    have hnG : IsMeagre G := by simpa only [B,Subtype.val_injective.preimage_image] using hm
    obtain ⟨x,hx⟩ := (dense_of_mem_residual (inter_mem nr hnG)).nonempty
    exact hx.2 hx.1
  have hBox : B ×ˢ Set.pi univ C⊆M := by
    rintro ⟨p,q⟩ ⟨⟨w,hw,rfl⟩,hq⟩
    have hqK : q∈K := eC.symm ▸ hq
    exact hG hw ⟨q,kV hqK⟩ hqK
  refine ⟨B,C,mB,nB,cC,hBox,?_⟩
  obtain ⟨f,mf,hf⟩ := hE B mB nB
  choose g mg hg using fun i=>(cC i).2
  let out (x : Z×FreeProductY alphabet) : Z×FreeProductY alphabet :=
    ((f x.1).val, fun i=>(g i (x.2 i)).val)
  have mOut : Measurable out :=
    (measurable_subtype_coe.comp (mf.comp measurable_fst)).prodMk
      (measurable_pi_iff.mpr fun i=>measurable_subtype_coe.comp
        ((mg i).comp ((measurable_pi_apply i).comp measurable_snd)))
  have hOut (x : Z×FreeProductY alphabet) : out x∈M :=
    hBox ⟨(f x.1).property,fun i _=>(g i (x.2 i)).property⟩
  exact ⟨fun x=>⟨out x,hOut x⟩,mOut.subtype_mk,fun x y=>
    (hf x.1 y.1).and (forall_congr' fun i=>hg i (x.2 i) (y.2 i))⟩

#print axioms printed_free_coordinate_product_4_6_5
end ExtraFactor

end
end InvariantsUniversality.Chapter4.CompactRectangles
