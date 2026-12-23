module
public import OddOrbitFull
public import SharpRepairFrontierMaps
import all OddOrbitFull
import all OddOrbitCountableBoth
import all SharpRepairFrontierMaps
public section
open MeasureTheory Set Function Filter
open scoped ENNReal Function.Involutive
open InvariantsUniversality.Transport.Transfer
namespace InvariantsUniversality.Transport.OddDiffuse

open InvariantsUniversality.Transport.OddCorrection
namespace ModNull
variable {G X : Type*} [Group G] [MulAction G X]
    [MeasurableSpace G] [StandardBorelSpace G]
    [MeasurableSpace X] [StandardBorelSpace X]

set_option maxHeartbeats 1200000 in
/-- Rectify a Borel representative of a finite-order element of the orbit
full group, without altering its a.e. map or score. No orbit relation is
assumed Borel, and all period/orbit quantifiers in the input are a.e. -/
theorem rectify_ae_periodic_orbit_map (μ : Measure X) [IsFiniteMeasure μ]
    (mAct : Measurable (fun p : G × X => p.1 • p.2))
    (t : X → X) (ht : MeasurePreserving t μ μ) (n : ℕ)
    (hOrbit : ∀ᵐ x ∂μ, PhysicalOrbit (G:=G) x (t x))
    (hPeriod : ∀ᵐ x ∂μ, (t^[n]) x=x) :
    ∃ t' : X → X, MeasurePreserving t' μ μ ∧ t'=ᵐ[μ] t ∧
      (∀ x, PhysicalOrbit (G:=G) x (t' x)) ∧ ∀ x, (t'^[n]) x=x := by
  classical
  obtain ⟨g,hg,hgAct⟩ := borel_transporter_under_finite_law μ measurable_id ht.measurable
    mAct (V:=(univ : Set (X × G))) MeasurableSet.univ
  let B := {x | (t^[n]) x=x ∧ t x=g x • x}
  have mB : MeasurableSet B :=
    (measurableSet_eq_fun (ht.measurable.iterate n) measurable_id).inter
      (measurableSet_eq_fun ht.measurable (mAct.comp (hg.prodMk measurable_id)))
  have hB : ∀ᵐ x ∂μ, x∈B := by
    filter_upwards [hOrbit,hPeriod,hgAct] with x ho hp hh
    obtain ⟨k,hk⟩ := ho
    exact ⟨hp,(hh ⟨k,mem_univ _,hk.symm⟩).2.symm⟩
  let C := ⋂ j : ℕ, (t^[j]) ⁻¹' B
  have mC : MeasurableSet C := MeasurableSet.iInter (fun j => (ht.measurable.iterate j) mB)
  have hC : ∀ᵐ x ∂μ, x∈C := by
    simp only [C,mem_iInter]
    exact ae_all_iff.2 (fun j => ae_transport_preserving (P:=fun x => x∈B) (ht.iterate j) hB)
  have hCB (x : X) (hx : x∈C) : x∈B := mem_iInter.1 hx 0
  have hCT (x : X) (hx : x∈C) : t x∈C := by
    apply mem_iInter.2
    intro j
    change (t^[j]) (t x)∈B
    rw [← Function.iterate_succ_apply]
    exact mem_iInter.1 hx (j+1)
  let t' := fun x => if x∈C then t x else x
  have ht'A : t' =ᵐ[μ] t := hC.mono (fun _ h => ite_eq_left h)
  refine ⟨t',⟨ht.measurable.ite mC measurable_id,(Measure.map_congr ht'A).trans ht.map_eq⟩,ht'A,?_,?_⟩
  · intro x
    by_cases hx : x∈C
    · exact ⟨g x,(ite_eq_left hx).trans (hCB x hx).2⟩
    · exact ⟨1,(ite_eq_right hx).trans (one_smul G x).symm⟩
  · intro x
    by_cases hx : x∈C
    · have hi : ∀ j y, y∈C → (t'^[j]) y=(t^[j]) y := by
        intro j
        induction j with
        | zero => intro y _; rfl
        | succ j ih =>
          intro y hy
          rw [Function.iterate_succ_apply,Function.iterate_succ_apply,
            show t' y=t y from ite_eq_left hy]
          exact ih (t y) (hCT y hy)
      exact (hi n x hx).trans (hCB x hx).1
    · have hfix : t' x=x := ite_eq_right hx
      exact Function.iterate_fixed hfix n

variable [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G] [BorelSpace G]

omit [StandardBorelSpace G] in
set_option maxHeartbeats 1500000 in
/-- Literal full-group reading of the printed theorem: all candidates are
Borel pmp versions with a.e. orbits and a.e. period; the maxima are
attained by pointwise periodic Borel automorphisms. -/
theorem printed_odd_correction_mod_null_full_group (μ : Measure X) [IsProbabilityMeasure μ]
    (mAct : Measurable (fun p : G × X => p.1 • p.2))
    (hμ : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ)
    (E : Setoid X) (mE : MeasurableSet {p : X × X | E.r p.1 p.2}) :
    let L := {x | physicalOddBalancedOrbit (G:=G) E x}
    let c := ∫⁻ x in L, ((({y | PhysicalOrbit (G:=G) x y} : Set X).encard : ℝ≥0∞))⁻¹ ∂μ
    let b := (physicalEdgeValue G μ E).toReal
    let score := fun t : X → X => (violationScore μ E t).toReal
    ∃ f m : X → X, MeasurePreserving f μ μ ∧ MeasurePreserving m μ μ ∧
      (∀ x, (f^[6]) x=x) ∧ Involutive m ∧
      (∀ x, PhysicalOrbit (G:=G) x (f x)) ∧ (∀ x, PhysicalOrbit (G:=G) x (m x)) ∧
      score f = b ∧ score m = b-c.toReal ∧
      (∀ t : X → X, MeasurePreserving t μ μ →
        (∀ᵐ x ∂μ, PhysicalOrbit (G:=G) x (t x)) → (∀ᵐ x ∂μ, (t^[6]) x=x) → score t≤score f) ∧
      (∀ t : X → X, MeasurePreserving t μ μ →
        (∀ᵐ x ∂μ, PhysicalOrbit (G:=G) x (t x)) → (∀ᵐ x ∂μ, (t^[2]) x=x) → score t≤score m) ∧
      (2/3 : ℝ) * score f ≤ score m ∧
      ((∀ x : X, ({y | PhysicalOrbit (G:=G) x y} : Set X).encard = 3) →
        (∀ x y : X, E.r x y ↔ x=y) → score m = (2/3 : ℝ) * score f) := by
  intro L c b score
  obtain ⟨f,m,hf,hm,h₆,h₂,hfO,hmO,hfs,hms,hfMax,hmMax,hRatio,hSharp⟩ :=
    printed_spatial_action_odd_correction μ mAct hμ E mE
  have hbfin : physicalEdgeValue G μ E ≠ ⊤ := hfs ▸ measure_ne_top μ _
  have hcfin : c ≠ ⊤ := by
    intro h
    change violationScore μ E m + c = _ at hms
    have e : physicalEdgeValue G μ E = ⊤ := by rw [← hms,h]; simp
    exact hbfin e
  have hmR : score m=b-c.toReal := by
    have h := congrArg ENNReal.toReal (show violationScore μ E m + c = _ from hms)
    have hmfin : violationScore μ E m ≠ ⊤ := measure_ne_top μ _
    rw [ENNReal.toReal_add hmfin hcfin] at h
    exact eq_sub_of_add_eq h
  refine ⟨f,m,hf,hm,h₆,h₂,hfO,hmO,congrArg ENNReal.toReal hfs,hmR,?_,?_,hRatio,hSharp⟩
  all_goals intro t ht hT hPer
  · obtain ⟨t',ht',hEq,hOrb,_⟩ := rectify_ae_periodic_orbit_map μ mAct t ht 6 hT hPer
    have hs : violationScore μ E t'=violationScore μ E t := measure_congr
      (hEq.mono fun x hx => by change (¬E.r x (t' x))=(¬E.r x (t x)); rw [hx])
    change (violationScore μ E t).toReal ≤ _
    rw [← hs]
    exact ENNReal.toReal_mono (measure_ne_top μ _) (hfMax t' ht' hOrb)
  · obtain ⟨t',ht',hEq,hOrb,hp⟩ := rectify_ae_periodic_orbit_map μ mAct t ht 2 hT hPer
    have hs : violationScore μ E t'=violationScore μ E t := measure_congr
      (hEq.mono fun x hx => by change (¬E.r x (t' x))=(¬E.r x (t x)); rw [hx])
    change (violationScore μ E t).toReal ≤ _
    rw [← hs]
    have hi : Involutive t' := by
      intro x
      simpa only [Function.iterate_succ_apply,Function.iterate_zero_apply] using hp x
    exact ENNReal.toReal_mono (measure_ne_top μ _) (hmMax t' ht' hi hOrb)

#print axioms rectify_ae_periodic_orbit_map
#print axioms printed_odd_correction_mod_null_full_group
end ModNull

end InvariantsUniversality.Transport.OddDiffuse
