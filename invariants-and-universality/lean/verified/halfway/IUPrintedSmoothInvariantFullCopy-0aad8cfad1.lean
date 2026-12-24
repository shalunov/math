import IUPrintedJointParameterizedPrefixCopyStock
import IUInstantiatedPrintedIntervalTheorem
import IUOrdinalConditionalSpine
import Mathlib.Topology.Baire.BaireMeasurable

universe u v

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical Topology
noncomputable section

/-- An actual dense orbit implies the invariant category zero-one law.
Only the Baire property of the tested set is used. -/
private theorem orbitBaire_zero_one {X : Type*} [TopologicalSpace X] [BaireSpace X]
    (A : Set X) (hA : BaireMeasurableSet A)
    (hTrans : ∀ U V : Set X, IsOpen U → IsOpen V → U.Nonempty → V.Nonempty →
      ∃ e : X ≃ₜ X, (∃ x∈U,e x∈V) ∧ ∀ x, x∈A ↔ e x∈A) :
    A∈residual X ∨ Aᶜ∈residual X := by
  obtain ⟨U,hU,eU⟩ := hA.residualEq_isOpen
  by_cases hN : U.Nonempty
  · left
    have hD : Dense U := by
      apply dense_iff_inter_open.2
      intro V hV hVn
      obtain ⟨e,⟨x,hx,hex⟩,hInv⟩ := hTrans U V hU hV hN hVn
      let W := U ∩ e ⁻¹' V
      have hW : IsOpen W := hU.inter (hV.preimage e.continuous)
      have hnW : W.Nonempty := ⟨x,hx,hex⟩
      have hPull : ∀ᶠ y : X in residual X, (e y∈A)=(e y∈U) :=
        (tendsto_residual_of_isOpenMap e.continuous e.isOpenMap).eventually eU
      have hGood := eU.and hPull
      obtain ⟨y,hy,hy'⟩ := (dense_of_mem_residual hGood).inter_open_nonempty W hW hnW
      have eA : y∈A ↔ y∈U := Iff.of_eq hy'.1
      have eeA : e y∈A ↔ e y∈U := Iff.of_eq hy'.2
      exact ⟨e y,hy.2,eeA.1 ((hInv y).1 (eA.2 hy.1))⟩
    filter_upwards [residual_of_dense_open hU hD,eU] with x h hx
    exact hx.mpr h
  · right
    have hE : U=∅ := not_nonempty_iff_eq_empty.1 hN
    filter_upwards [eU] with x hx
    have h₀ : x∉U := by simp [hE]
    exact fun h ↦ h₀ (hx.mp h)

private def noPairOpenFamily {L : LadderSystem.{u}} {a : Ordinal.{u}} (S : PrintedSchedule L a) :
    PrintedPairOpenFamily.{u,0} S where
  index := Empty
  countable := inferInstance
  pattern := Empty.elim
  split := Empty.elim
  test := fun i ↦ nomatch i
  testOpen := fun i ↦ nomatch i
  testDense := fun i ↦ nomatch i

theorem instantiatedPrintedInterval_widthTwo {a : Ordinal.{u}}
    (M : InstantiatedPrintedIntervalTheorem a) : PrintedWidthTwo (L := M.L) a := by
  rintro r s ⟨q⟩ ⟨t⟩ h
  have h' := M.spacing q.limit t.limit q.isLimit t.isLimit q.index t.index
  rw [q.atRank,t.atRank] at h'
  exact h' h

/-- Use one fixed printed bottom/payload corpus and then change only its
coordinate reindexing. The exact same point has a dense orbit. -/
theorem printedSingleCorpus_dense_orbit {a : Ordinal.{u}}
    (hc : Countable (Iio a)) (ha : 0<a) (M : InstantiatedPrintedIntervalTheorem a) :
    let D := printedDiagramSpec M.schedule
    ∃ p : Diagram D, ∀ V : Set (Diagram D), IsOpen V → V.Nonempty →
      ∃ F : RawReindexing D, F.map p∈V := by
  let S := M.schedule
  let D := printedDiagramSpec S
  let F : PrintedSingleOpenFamily S := ⟨⟨0,ha⟩,rfl,fun _ ↦ univ,fun _ ↦ isOpen_univ,fun _ ↦ dense_univ⟩
  obtain ⟨tag,E,Q,A,hPool,hF,_,hA,hT⟩ := printedActualCorpus_joint_inputs hc F (noPairOpenFamily S)
  let C := printedConcreteMasterCorpus S hc tag E Q (fun r ℓ B=>A (printedLookupKey tag r ℓ B))
  have hv (r : Rank a) : Nonempty (D.shape r).Entry := by cases D.shape r <;> infer_instance
  let p : Diagram D×PrintedCantor := (fun r _ ↦ Classical.choice (hv r),
    fun _ ↦ false)
  refine ⟨C p.1,?_⟩
  intro V hV hN
  obtain ⟨R,_,_,_,hr⟩ := printedActualCorpus_parameterized_single_enumeration hc tag E Q A
      hA hPool hT F hF (instantiatedPrintedInterval_widthTwo M) V hV hN
  exact ⟨R p,(hr p).1⟩

/-- Invariant measurable Cantor readouts are residual-constant and the
literal full template reduces into one constant fiber. Only the
checked unary prefix-preserving copy is invoked. -/
theorem printed_profile_full_diagram_copy
    {a : Ordinal.{u}} (hc : Countable (Iio a)) (ha : 0<a) (M : InstantiatedPrintedIntervalTheorem a)
    (f : Diagram (printedDiagramSpec M.schedule)→(ℕ→Bool)) (mf : Measurable f)
    (hI : ∀ x y, Prefix (printedDiagramSpec M.schedule) a x y → f x = f y) :
    let D := printedDiagramSpec M.schedule
    ∃ c : ℕ→Bool, ∃ g : Diagram D→Diagram D, Measurable g ∧
      (∀ x,f (g x)=c) ∧ ∀ x y,Prefix D a x y ↔ Prefix D a (g x) (g y) := by
  let S := M.schedule
  let D := printedDiagramSpec S
  let _ : Countable (Rank a) := hc
  let _ : BorelSpace (Diagram D) := printedDiagram_hasBorel D hc
  let _ : PolishSpace (Diagram D) := diagramPolish D
  obtain ⟨p,hp⟩ := printedSingleCorpus_dense_orbit hc ha M
  have hBits (n : ℕ) : ∃ b : Bool, {x | f x n=b}∈residual (Diagram D) := by
    let A := {x | f x n=true}
    have mA : MeasurableSet A := ((measurable_pi_apply n).comp mf) (measurableSet_singleton true)
    have h := orbitBaire_zero_one A mA.baireMeasurableSet (by
      intro U V hu hv hU hV
      obtain ⟨L,hL⟩ := hp U hu hU
      obtain ⟨R,hR⟩ := hp V hv hV
      let e := L.homeomorph.symm.trans R.homeomorph
      refine ⟨e,⟨L.map p,hL,?_⟩,?_⟩
      · change R.map (L.inverse.map (L.map p))∈V
        rwa [L.mapInverse]
      intro x
      have e₁ := hI x (L.inverse.map x) (L.inverse.prefixRelated x a)
      have e₂ := hI _ _ (R.prefixRelated (L.inverse.map x) a)
      change f x n=true ↔ f (R.map (L.inverse.map x)) n=true
      rw [e₁,e₂])
    rcases h with hs|hs
    · exact ⟨true,hs⟩
    refine ⟨false,?_⟩
    convert hs using 1
    ext x
    change f x n=false ↔ ¬ f x n=true
    cases f x n <;> simp
  choose c hc' using hBits
  have hRes : (⋂ n,{x | f x n=c n})∈residual (Diagram D) := countable_iInter_mem.2 hc'
  obtain ⟨W,hW,hWG,hWD⟩ := mem_residual.1 hRes
  obtain ⟨U,hU,he⟩ := hWG.eq_iInter_nat
  have hUD (i : ℕ) : Dense (U i) := hWD.mono (by rw [he]; exact iInter_subset U i)
  let F : PrintedSingleOpenFamily S := ⟨⟨0,ha⟩,rfl,U,hU,hUD⟩
  obtain ⟨tag,E,Q,A,R,_,_,_,_,_,hg,_,_,hR,hPref⟩ :=
    printedActualCorpus_joint_parameterized_prefix_copy hc F (noPairOpenFamily S)
      (instantiatedPrintedInterval_widthTwo M) univ isOpen_univ (by
        exact ⟨p,mem_univ _⟩)
  let H (x : Diagram D×PrintedCantor) := (R x).map
    (printedConcreteMasterCorpus S hc tag E Q (fun r ℓ B=>A (printedLookupKey tag r ℓ B)) x.1)
  let g (x : Diagram D) := H (x,fun _ ↦ false)
  refine ⟨c,g,hg.comp (measurable_id.prodMk measurable_const),?_,fun x y ↦ (hPref a (x,fun _ ↦ false) (y,fun _ ↦ false)).symm⟩
  intro x
  have hx : g x∈W := by
    rw [he]
    exact mem_iInter.2 (hR (x,fun _ ↦ false)).2
  exact funext (fun n ↦ mem_iInter.1 (hW hx) n)

/-- Transport the full constant fibre to an arbitrary standard Borel
presentation of the same actual Friedman--Stanley degree. -/
theorem printed_profile_full_fiber
    {a : Ordinal.{u}} (hc : Countable (Iio a)) (ha : 0<a) (M : InstantiatedPrintedIntervalTheorem a)
    {Z : Type v} [MeasurableSpace Z] (F : Setoid Z)
    (hE : Chapter1.Reduces (FS M.L a).rel F.r ∧ Chapter1.Reduces F.r (FS M.L a).rel)
    (f : Z→(ℕ→Bool)) (mf : Measurable f) (hf : ∀ z z',F.r z z' → f z=f z') :
    ∃ z : Z, ∃ j : Z→{x | f x=f z}, Measurable j ∧
      ∀ x y,F.r x y ↔ F.r (j x).val (j y).val := by
  obtain ⟨⟨p,mp,hp⟩,⟨r,mr,hr⟩⟩ := M.initial a ha le_rfl
  obtain ⟨e,me,he⟩ := hE.1
  obtain ⟨g,mg,hg⟩ := hE.2
  let f₀ := f ∘ e ∘ r
  have m₀ : Measurable f₀ := mf.comp (me.comp mr)
  obtain ⟨c,h,mh,hcst,hh⟩ := printed_profile_full_diagram_copy hc ha M f₀ m₀
    (fun x y hxy ↦ hf _ _ ((he _ _).1 ((hr _ _).1 hxy)))
  let D := printedDiagramSpec M.schedule
  have hv (i : Rank a) : Nonempty (D.shape i).Entry := by cases D.shape i <;> infer_instance
  let d : Diagram D := fun i _ ↦ Classical.choice (hv i)
  let z := e (r (h d))
  let j₀ : Z→Z := e ∘ r ∘ h ∘ p ∘ g
  have mj : Measurable j₀ := me.comp (mr.comp (mh.comp (mp.comp mg)))
  have hj (x : Z) : f (j₀ x)=f z := (hcst (p (g x))).trans (hcst d).symm
  exact ⟨z,fun x ↦ ⟨j₀ x,hj x⟩,mj.subtype_mk,fun x y ↦
    (hg x y).trans ((hp _ _).trans ((hh _ _).trans ((hr _ _).trans (he _ _))))⟩

#print axioms instantiatedPrintedInterval_widthTwo
#print axioms printedSingleCorpus_dense_orbit
#print axioms printed_profile_full_diagram_copy
#print axioms printed_profile_full_fiber

end
end InvariantsUniversality.Chapter4.Interval
