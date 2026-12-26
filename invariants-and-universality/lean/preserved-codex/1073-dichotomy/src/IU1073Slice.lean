import IU1073Base

/-!
The single-valued alternative of InvariantChoice, §“Finite-valued random-slice rigidity”,
for the actual target relation.  The posterior and paired-law arguments below specialize
the Fused native core to one tag.  The observed value is in Y throughout.
-/

namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open Set Filter MeasureTheory
open scoped Classical
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.Chapter8.ClassHitTests (rawXor)
open InvariantsUniversality.Chapter8.DegreeObstructions
  (actual_degree_finite_flip actualDegree_eq_iff)
open InvariantsUniversality.Chapter8.UltrafilterRepresentation (finite_flip_zero_one)
open InvariantsUniversality.InvariantChoice.DyadicSpectralGap (finiteUniform)

variable {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y]

set_option maxHeartbeats 1200000 in
private theorem singleton_roster_countable_fibers
    (F : Y → Y → Prop) (hF : Equivalence F)
    (mF : MeasurableSet {p : Y × Y | F p.1 p.2})
    (cF : ∀ y, {z | F y z}.Countable)
    (b : Cantor) (T : Cantor → Y) (mT : Measurable T)
    (matchT : ∀ w z, actualTapeDegreeSame (physicalInterleaveTape b w)
      (physicalInterleaveTape b z) → F (T w) (T z))
    (hno : ∀ y, (fairHaar.map T) {y} = 0) :
    ∃ C : Set Cantor, MeasurableSet C ∧ fairHaar Cᶜ = 0 ∧
      ∀ y, {w | w ∈ C ∧ T w = y}.Countable := by
  let D : Cantor × Fin 1 → Y := T ∘ Prod.fst
  have mD : Measurable D := mT.comp measurable_fst
  have hnoD (y : Y) : (fairHaar.prod (finiteUniform (Fin 1))).map D {y} = 0 := by
    have hfst : MeasurePreserving Prod.fst (fairHaar.prod (finiteUniform (Fin 1))) fairHaar :=
      measurePreserving_fst
    unfold D
    rw [← Measure.map_map mT measurable_fst, hfst.map_eq]
    exact hno y
  have hRoster : ∃ C : Set (Cantor × Fin 1), MeasurableSet C ∧
      (fairHaar.prod (finiteUniform (Fin 1))) Cᶜ = 0 ∧
      ∀ y, (C ∩ D ⁻¹' {y}).Countable := by
    let : MeasurableSpace (Equiv.Perm (Fin 1)) := ⊤
    let : MeasurableSingletonClass (Equiv.Perm (Fin 1)) := ⟨fun _ => trivial⟩
    refine actualBorelResidualRoster_countable_fibres_from_native_core (k := 1)
      b (by decide) D mD F univ (by simp) (fun _ _ i j _ => Subsingleton.elim i j)
      (fun w _ z _ he i => ⟨i, matchT w z he⟩)
      (fun o => nativeTapeReblock_preserves_fair_fin_product (1 + 2) o.val) ?_ hnoD
    intro V mV hDistinct hSingle hPaired hSize
    refine native_finite_roster_atoms_or_countable_fibers
      (I := Fin (1 + 2)) (K := Fin 1) (Y := Y) V F hF mF cF mV hDistinct hSingle ?_ hSize
    intro o
    refine NativeInputMovesPreserveRoster.changeFintype
      (source := inferInstanceAs (Fintype (NativeInitial o.val (Fin (1 + 2)))))
      F (nativePairedRoster V o.val) ?_
    exact hPaired o
  obtain ⟨C, mC, hC, hcount⟩ := hRoster
  let tag : Cantor → Cantor × Fin 1 := fun w => (w, 0)
  have inj : Function.Injective tag := fun _ _ e => congrArg Prod.fst e
  refine ⟨tag ⁻¹' C, measurable_prodMk_right mC, ?_, fun y => (hcount y).preimage inj⟩
  have hall : ∀ᵐ t ∂fairHaar.prod (finiteUniform (Fin 1)), t ∈ C := hC
  change ∀ᵐ w ∂fairHaar, (w, (0 : Fin 1)) ∈ C
  filter_upwards [Measure.ae_ae_of_ae_prod hall] with w hw
  obtain ⟨i, hi⟩ := hw.exists
  rwa [Subsingleton.elim i (0 : Fin 1)] at hi

/-- For a fixed base, a positive point mass forces one class a.e.  In the atomless
case it is the point fibers of the slice that are countable on a conull Borel set. -/
theorem fixed_base_slice_dichotomy
    (F : Y → Y → Prop) (hF : Equivalence F)
    (mF : MeasurableSet {p : Y × Y | F p.1 p.2})
    (cF : ∀ y, {z | F y z}.Countable)
    (f : Cantor → Y) (mf : Measurable f)
    (hom : ∀ x y, actualTapeDegreeSame x y → F (f x) (f y)) (b : Cantor) :
    (∃ y, ∀ᵐ w ∂fairHaar, F (f (physicalInterleaveTape b w)) y) ∨
    (∃ C : Set Cantor, MeasurableSet C ∧ fairHaar Cᶜ = 0 ∧
      ∀ y, {w | w ∈ C ∧ f (physicalInterleaveTape b w) = y}.Countable) := by
  let T := f ∘ physicalInterleaveTape b
  have mT : Measurable T := mf.comp (actualFixedSection_measurable false b)
  have matchT (w z : Cantor) (h : actualTapeDegreeSame
      (physicalInterleaveTape b w) (physicalInterleaveTape b z)) : F (T w) (T z) := hom _ _ h
  by_cases hno : ∀ y, (fairHaar.map T) {y} = 0
  · exact Or.inr (singleton_roster_countable_fibers F hF mF cF b T mT matchT hno)
  obtain ⟨y, hy⟩ := not_forall.mp hno
  rw [Measure.map_apply mT (measurableSet_singleton y)] at hy
  let A := {w | F (T w) y}
  have mA : MeasurableSet A := (mT.prodMk (measurable_const (a := y))) mF
  have hpos : fairHaar A ≠ 0 := by
    intro hz
    apply hy
    refine measure_mono_null ?_ hz
    intro w hw
    change T w = y at hw
    change F (T w) y
    rw [hw]
    exact hF.refl y
  refine Or.inl ⟨y, ?_⟩
  change ∀ᵐ w ∂fairHaar, w ∈ A
  apply (ae_iff_measure_eq mA.nullMeasurableSet).mpr
  rw [measure_univ]
  refine (finite_flip_zero_one A mA.nullMeasurableSet ?_).resolve_left hpos
  intro g hg
  ext w
  have hdeg : actualTapeDegreeSame (rawXor g w) w :=
    (actualDegree_eq_iff _ _).mp (actual_degree_finite_flip w g hg)
  have hrel := matchT (rawXor g w) w
    ⟨physicalInterleaveTape_fixedBase_mono hdeg.1, physicalInterleaveTape_fixedBase_mono hdeg.2⟩
  exact ⟨fun h => hF.trans (hF.symm hrel) h, fun h => hF.trans hrel h⟩

end InvariantsUniversality.InvariantChoice.FiniteSlices

#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.fixed_base_slice_dichotomy
