import PrintedRawUltrafilterFlip845

open Set Function Filter MeasureTheory Topology
open InvariantsUniversality.Chapter8.RawRepresentations
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.Chapter8.ClassHitTests
open InvariantsUniversality.Chapter8.MissingMass
open InvariantsUniversality.JPCube (fairHaar)
open scoped ENNReal Topology BigOperators
namespace InvariantsUniversality.Chapter8.UltrafilterRepresentation
noncomputable section

theorem nat_ultrafilter_principal (ad : RawTapeDeterminacy) (u : Ultrafilter ℕ) :
    ∃ n, u=pure n := by
  rcases u.le_cofinite_or_eq_pure with f|p
  · let A : Set Tape := {r | {i | r i=true}∈u}
    have ma := rawTapeDet_nullMeasurable ad fairHaar A
    have inv : ∀ g : Tape,(∃ n : ℕ,∀ i ≥ n,g i=false) → rawXor g ⁻¹' A=A := by
      rintro g ⟨n,hn⟩
      have large : Set.Ici n ∈ u := f (by
        rw [Filter.mem_cofinite,compl_Ici]
        exact finite_lt_nat n)
      ext r
      change {i | rawXor g r i=true}∈u ↔ {i | r i=true}∈u
      constructor
      · intro h
        apply mem_of_superset (inter_mem h large)
        intro i hi
        simpa [rawXor,hn i hi.2] using hi.1
      · intro h
        apply mem_of_superset (inter_mem h large)
        intro i hi
        simpa [rawXor,hn i hi.2] using hi.1
    have rev : rawXor (fun _=>true) ⁻¹' A=Aᶜ := by
      ext r
      change {i | rawXor (fun _=>true) r i=true}∈u ↔ {i | r i=true}∉u
      rw [show {i | rawXor (fun _=>true) r i=true}={i | r i=true}ᶜ from by
        ext i; cases h : r i <;> simp [rawXor,h],Ultrafilter.compl_mem_iff_notMem]
    have eq : fairHaar Aᶜ=fairHaar A := by
      rw [←rev,fair_preimage_raw_flip_null _ ma]
    have mass := measure_add_measure_compl₀ ma
    rw [eq,measure_univ] at mass
    rcases finite_flip_zero_one A ma inv with zero|one
    · simp [zero] at mass
    · norm_num [one] at mass
  · exact p

theorem ultrafilter_countable_meets (ad : RawTapeDeterminacy) {Y : Type*} (u : Ultrafilter Y)
    (U : ℕ→Set Y) (hu : ∀ n,U n∈u) : (⋂ n,U n)∈u := by
  classical
  by_contra bad
  let D : Set Y := (⋂ n,U n)ᶜ
  have dl : D∈u := Ultrafilter.compl_mem_iff_notMem.mpr bad
  have witness (y : Y) (h : y∈D) : ∃ n,y∉U n := by
    simpa [D] using h
  let f (y : Y) : ℕ := if h : y∈D then Nat.find (witness y h) else 0
  obtain ⟨n,e⟩ := nat_ultrafilter_principal ad (u.map f)
  have need : f ⁻¹' {n}∈u :=
    Ultrafilter.mem_map.mp (e.symm ▸ (Ultrafilter.mem_pure.mpr (mem_singleton n)))
  obtain ⟨y,⟨hy,hd⟩,hf⟩ := Filter.nonempty_of_mem (inter_mem (inter_mem (hu n) dl) need)
  have eh : f y=n := hf
  have miss : y∉U (f y) := by
    simpa only [f,dite_eq_left hd] using Nat.find_spec (witness y hd)
  exact miss (eh.symm ▸ hy)

theorem ultrafilter_countable_union_iff (ad : RawTapeDeterminacy) {Y : Type*} (u : Ultrafilter Y)
    (U : ℕ→Set Y) : (⋃ n,U n)∈u ↔ ∃ n,U n∈u := by
  constructor
  · intro h
    by_contra! none
    have e : (⋂ n,(U n)ᶜ)∈u :=
      ultrafilter_countable_meets ad u _ (fun n=>Ultrafilter.compl_mem_iff_notMem.mpr (none n))
    rw [←compl_iUnion] at e
    exact (Ultrafilter.compl_mem_iff_notMem.mp e) h
  · rintro ⟨n,h⟩
    exact mem_of_superset h (subset_iUnion U n)

def ultrafilterIndicator {Y : Type*} (u : Ultrafilter (QuotientCarrier Y))
    (A : Set (QuotientCarrier Y)) : ℝ≥0∞ := by
  classical
  exact if A∈u then 1 else 0

theorem ultrafilterIndicator_sum (ad : RawTapeDeterminacy) {Y : Type*}
    (u : Ultrafilter (QuotientCarrier Y)) (S : ℕ→Set (QuotientCarrier Y))
    (dis : Pairwise (Disjoint on S)) :
    ultrafilterIndicator u (⋃ n,S n)=∑' n,ultrafilterIndicator u (S n) := by
  by_cases hu : (⋃ n,S n)∈u
  · obtain ⟨n,hn⟩ := (ultrafilter_countable_union_iff ad u S).mp hu
    have other (i : ℕ) (h : i≠n) : S i∉u := by
      intro hi
      exact (Set.disjoint_left.mp (dis h)) (Filter.nonempty_of_mem (inter_mem hi hn)).choose_spec.1
        (Filter.nonempty_of_mem (inter_mem hi hn)).choose_spec.2
    have vanish (i : ℕ) (h : i≠n) : ultrafilterIndicator u (S i)=0 := by
      simp [ultrafilterIndicator,other i h]
    rw [tsum_eq_single n vanish]
    simp [ultrafilterIndicator,hu,hn]
  · have no (i : ℕ) : S i∉u := fun h=>hu ((ultrafilter_countable_union_iff ad u S).mpr ⟨i,h⟩)
    simp [ultrafilterIndicator,hu,no]

def ultrafilterProbability (ad : RawTapeDeterminacy) {Y : Type*}
    (u : Ultrafilter (QuotientCarrier Y)) : Measure (QuotientCarrier Y) :=
  Measure.ofMeasurable (fun A _=>ultrafilterIndicator u A)
    (by simp [ultrafilterIndicator]) (fun {_} _ dis=>ultrafilterIndicator_sum ad u _ dis)

theorem ultrafilterProbability_apply (ad : RawTapeDeterminacy) {Y : Type*}
    (u : Ultrafilter (QuotientCarrier Y)) (A : Set (QuotientCarrier Y)) :
    ultrafilterProbability ad u A=ultrafilterIndicator u A :=
  Measure.ofMeasurable_apply _ (quotient_measurable A)

instance ultrafilterProbability_prob (ad : RawTapeDeterminacy) {Y : Type*}
    (u : Ultrafilter (QuotientCarrier Y)) : IsProbabilityMeasure (ultrafilterProbability ad u) := ⟨by
  rw [ultrafilterProbability_apply]
  rw [ultrafilterIndicator,ite_eq_left (show univ∈u from Filter.univ_mem)]⟩

theorem ultrafilter_ae_iff (ad : RawTapeDeterminacy) {Y : Type*}
    (u : Ultrafilter (QuotientCarrier Y)) (p : QuotientCarrier Y→Prop) :
    (∀ᵐ y ∂ultrafilterProbability ad u,p y) ↔ {y | p y}∈u := by
  rw [ae_iff,ultrafilterProbability_apply]
  have E : {y | ¬p y}={y | p y}ᶜ := rfl
  rw [E,ultrafilterIndicator,Ultrafilter.compl_mem_iff_notMem]
  by_cases h : {y | p y}∈u <;> simp [h]

#print axioms nat_ultrafilter_principal
#print axioms ultrafilter_countable_meets
#print axioms ultrafilterProbability_apply
end
end InvariantsUniversality.Chapter8.UltrafilterRepresentation
