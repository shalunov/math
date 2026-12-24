import IUPrimeExtensionCategoryTests

open Set Function Filter MeasureTheory Topology TopologicalSpace
open scoped Classical Topology
namespace InvariantsUniversality.PrimeExtension

theorem categoryPositive_preserves_rank {Y : Type*} [TopologicalSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] {f : Cantor→Y} (hf : Measurable f)
    {a : Ordinal.{0}} {B : Set (Y×Y)} (hB : PrimeSigma a B)
    {U : Set CantorPair} (hU : IsOpen U) :
    PrimeSigma a (categoryPositive f B U) := by
  obtain ⟨P,hPcnt,hP0,hP⟩ := exists_countable_basis CantorPair
  let : Countable P := hPcnt.to_subtype
  let p0 : CantorPair := (fun _=>false,fun _=>false)
  obtain ⟨V,hV,_,_⟩ := hP.exists_subset_of_mem_open (Set.mem_univ p0) isOpen_univ
  let : Nonempty P := ⟨⟨V,hV⟩⟩
  obtain ⟨e,he⟩ := exists_surjective_nat (ℕ×P)
  revert U
  induction hB with
  | openSet a B hb =>
    intro U hU
    exact PrimeSigma.openSet a _ (categoryPositive_open hf hb U)
  | countableUnion a b T hb hlt hT ih =>
    intro U hU
    rw [categoryPositive_iUnion]
    let piece (v : ℕ×P) : Set Cantor :=
      if v.2.val⊆U then categoryPositive f (T v.1) v.2.val else univ
    have cp (v : ℕ×P) : PrimeSigma (b v.1) (piece v) := by
      by_cases h : v.2.val⊆U
      · simpa only [piece,ite_eq_left h] using ih v.1 (hP.isOpen v.2.property)
      · simpa only [piece,ite_eq_right h] using
          (PrimeSigma.openSet (b v.1) (Set.univ : Set Cantor) isOpen_univ)
    have eq : (⋃ i,categoryPositive f (T i)ᶜ U) = ⋃ n,(piece (e n))ᶜ := by
      ext x
      simp only [mem_iUnion]
      constructor
      · rintro ⟨i,hi⟩
        rw [categoryPositive_compl_eq hf (hT i).measurableSet hU hP hP0] at hi
        obtain ⟨V,hv⟩ := mem_iUnion.mp hi
        obtain ⟨n,hn⟩ := he (i,V)
        refine ⟨n,?_⟩
        rw [hn]
        by_cases h : V.val⊆U
        · simpa only [piece,ite_eq_left h] using hv
        · simp only [ite_eq_right h,mem_empty_iff_false] at hv
      · rintro ⟨n,hn⟩
        refine ⟨(e n).1,?_⟩
        rw [categoryPositive_compl_eq hf (hT (e n).1).measurableSet hU hP hP0]
        apply mem_iUnion.mpr
        refine ⟨(e n).2,?_⟩
        by_cases h : (e n).2.val ⊆ U
        · simpa only [piece,ite_eq_left h] using hn
        · exact False.elim (hn (by simp [piece,h]))
    rw [eq]
    exact PrimeSigma.countableUnion a (fun n=>b (e n).1) (fun n=>piece (e n))
      (fun n=>hb _) (fun n=>hlt _) (fun n=>cp _)

theorem categoryFull_preserves_rank {Y : Type*} [TopologicalSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] {f : Cantor→Y} (hf : Measurable f)
    {a : Ordinal.{0}} {B : Set (Y×Y)} (hB : PrimePi a B)
    {U : Set CantorPair} (hU : IsOpen U) : PrimePi a (categoryFull f B U) := by
  rw [categoryFull_eq,PrimePi,compl_compl]
  exact categoryPositive_preserves_rank hf hB hU

theorem comeager_pair_iff_sections {S : Set CantorPair} (mS : MeasurableSet S) :
    S∈residual CantorPair ↔ ∀ᶠ z in residual Cantor,{x : Cantor | (z,x)∈S}∈residual Cantor := by
  let : PolishSpace Bool :=
    ((continuous_of_discreteTopology : Continuous Bool.toNat).isClosedEmbedding
      (show Injective Bool.toNat by decide)).polishSpace
  let : PolishSpace Cantor := PolishSpace.mk
  constructor
  · exact InvariantsUniversality.Chapter4.Interval.eventually_comeager_sections
  · intro sec
    by_contra hn
    obtain ⟨U,hU,h⟩ := mS.compl.residualEq_isOpen
    have nU : U.Nonempty := by
      by_contra hh
      apply hn
      exact h.mem_iff.mono (fun p hp=> not_not.mp (fun hp' => hh ⟨p,hp.mp hp'⟩))
    obtain ⟨⟨z,x⟩,hzx⟩ := nU
    obtain ⟨A,B,hA,hB,hz,hx,sub⟩ := isOpen_prod_iff.mp hU z x hzx
    have ha : ∀ᶠ p : CantorPair in residual _,p ∈ A×ˢB → p∉S :=
      h.mem_iff.mono (fun p hp hp'=>hp.mpr (sub hp'))
    have hb : ∀ᶠ z in residual Cantor, ∀ᶠ x in residual Cantor,
        (z,x)∈A×ˢB → (z,x)∉S :=
      InvariantsUniversality.Chapter4.Interval.eventually_comeager_sections ha
    obtain ⟨q,hq,hsq,htq⟩ := (dense_of_mem_residual (sec.and hb)).inter_open_nonempty A hA ⟨z,hz⟩
    have hsq' : ∀ᶠ x in residual Cantor,(q,x)∈S := hsq
    have htq' : ∀ᶠ x in residual Cantor,(q,x)∈A×ˢB → (q,x)∉S := htq
    obtain ⟨r,hr,hrs,hrt⟩ := (dense_of_mem_residual (hsq'.and htq')).inter_open_nonempty B hB ⟨x,hx⟩
    exact hrt ⟨hq,hr⟩ hrs

theorem categoryIdeal_codes_exact {Y : Type*} [MeasurableSpace Y] {f : Cantor→Y}
    {F : Y→Y→Prop} (hF : Equivalence F)
    (mF : MeasurableSet {p : Y×Y | F p.1 p.2}) (mf : Measurable f) :
    (shiftIdeal (residual Cantor) shift_tendsto_residual f F hF).codes =
      categoryFull f {p : Y×Y | F p.1 p.2} univ := by
  let : PolishSpace Bool :=
    ((continuous_of_discreteTopology : Continuous Bool.toNat).isClosedEmbedding
      (show Injective Bool.toNat by decide)).polishSpace
  let : PolishSpace Cantor := PolishSpace.mk
  ext a
  change (∀ z,goodShift (residual Cantor) f F (maskTape (boolCode (bitsSupport a)) z)) ↔
    (∀ᶠ p : CantorPair in residual _,p∈Set.univ → p∈resampleEvent f {p : Y×Y | F p.1 p.2} a)
  let : (residual Cantor).NeBot := ⟨fun h => by
    have hh : (∅ : Set Cantor) ∈ residual Cantor := by rw [h]; simp
    have h' := (dense_of_mem_residual hh).nonempty
    simp only [Set.not_nonempty_empty] at h'⟩
  rw [support_then_mask, ← goodShift_masks_all shift_tendsto_residual (f:=f) (F:=F)
    (fun {_ _ _} a b=>hF.trans a b) a]
  have h := (comeager_pair_iff_sections (resampleEvent_borel mf mF a)).symm
  have E : (∀ᶠ p : CantorPair in residual _,
      p∈resampleEvent f {p : Y×Y | F p.1 p.2} a) ↔
    (∀ᶠ p : CantorPair in residual _,p∈Set.univ → p∈resampleEvent f {p : Y×Y | F p.1 p.2} a) :=
    eventually_congr (Eventually.of_forall (fun _=>by simp))
  exact h.trans E

theorem full_category_class_from_allShifts {Y : Type*} [MeasurableSpace Y]
    {f : Cantor→Y} {F : Y→Y→Prop} (hf : Measurable f)
    (mF : MeasurableSet {p : Y×Y | F p.1 p.2})
    (h : ∀ t,goodShift (residual Cantor) f F t) :
    ∃ y : Y,∀ᶠ x in residual Cantor,F (f x) y := by
  let : PolishSpace Bool :=
    ((continuous_of_discreteTopology : Continuous Bool.toNat).isClosedEmbedding
      (show Injective Bool.toNat by decide)).polishSpace
  let : PolishSpace Cantor := PolishSpace.mk
  let a : Cantor := fun _=>true
  let B : Set (Y×Y) := {p | F p.1 p.2}
  have r : resampleEvent f B a ∈ residual CantorPair := by
    apply (comeager_pair_iff_sections (resampleEvent_borel hf mF a)).2
    exact Eventually.of_forall (fun z=>h (maskTape a z))
  have raw := (tendsto_residual_of_isOpenMap rawShear.continuous rawShear.isOpenMap).eventually r
  have rp : {p : CantorPair | F (f p.2) (f p.1)} ∈ residual CantorPair := by
    apply raw.mono
    intro p hp
    change resampleRead f a (rawShear p) ∈ B at hp
    rw [resampleRead_rewrite_raw] at hp
    change F (f p.2) (f (rawRowSplice a p.1 p.2)) at hp
    have eq : rawRowSplice a p.1 p.2 = p.1 := by funext i; rfl
    rwa [eq] at hp
  obtain ⟨z,hz⟩ := (dense_of_mem_residual
    (InvariantsUniversality.Chapter4.Interval.eventually_comeager_sections rp)).nonempty
  exact ⟨f z,hz⟩

theorem primeCompose_category_constancy {Y : Type*} [TopologicalSpace Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {a : Ordinal.{0}} {F : Y→Y→Prop} {f : Cantor→Y} (mF : PrimePi a {p : Y×Y | F p.1 p.2})
    (hF : Equivalence F) (hf : Measurable f) {I J : BitIdeal ℕ}
    (hI : ∀ T : BitIdeal ℕ,T.Proper → I.sets ⊆ T.sets → ¬ PrimePi a T.codes)
    (hHom : ∀ x y,(primeCompose I J).Rel x y → F (f x) (f y)) :
    ∃ y : Y,∀ᶠ x in residual Cantor,F (f x) y := by
  apply full_category_class_from_allShifts hf mF.measurableSet
  apply no_proper_extension_means_all_shifts hI hHom
  rw [categoryIdeal_codes_exact hF mF.measurableSet hf]
  exact categoryFull_preserves_rank hf mF isOpen_univ

end InvariantsUniversality.PrimeExtension
