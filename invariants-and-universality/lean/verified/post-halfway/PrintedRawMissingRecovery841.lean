import PrintedRawMissingMaxTest841

open Set Function Filter MeasureTheory Topology
open InvariantsUniversality.Chapter8.RawRepresentations
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.Chapter8.ClassHitTests
open InvariantsUniversality.JPCube (fairHaar)
open scoped ENNReal Topology BigOperators
namespace InvariantsUniversality.Chapter8.MissingMass
noncomputable section

theorem rawTrace_of_tape_game (ad : RawTapeDeterminacy) {Y : Type*} (q : Tape→QuotientCarrier Y) :
    RawTraceCompletion q :=
  rawTraceCompletion_from_concrete_budget_determinacy q (rawTapeDet_trace ad q)

theorem rawRepresented_add {Y : Type*} (q : Tape→QuotientCarrier Y)
    (h : RawTraceCompletion q) {σ τ : Measure (QuotientCarrier Y)}
    (s : RawRepresented q σ) (t : RawRepresented q τ) : RawRepresented q (σ+τ) := by
  obtain ⟨ρ,finρ,rfl⟩ := s
  obtain ⟨ν,finν,rfl⟩ := t
  let _ : IsFiniteMeasure ρ := finρ
  let _ : IsFiniteMeasure ν := finν
  refine ⟨ρ+ν,inferInstance,?_⟩
  ext1 B _
  rw [rawPush_apply q h (ρ+ν),Measure.add_apply,Measure.add_apply,
    rawPush_apply q h ρ,rawPush_apply q h ν]

theorem rawRepresented_smul_of_finite {Y : Type*} (q : Tape→QuotientCarrier Y)
    (h : RawTraceCompletion q) {σ : Measure (QuotientCarrier Y)}
    (s : RawRepresented q σ) (u : ℝ≥0∞) (hu : u≠∞) : RawRepresented q (u • σ) := by
  obtain ⟨ρ,finρ,rfl⟩ := s
  let _ : IsFiniteMeasure ρ := finρ
  exact ⟨u • ρ,ρ.smul_finite hu,rawPush_smul_finite q h ρ u hu⟩

theorem rawRepresented_dirac {Y : Type*} (q : Tape→QuotientCarrier Y)
    (h : RawTraceCompletion q) (t : Tape) : RawRepresented q (Measure.dirac (q t)) := by
  refine ⟨Measure.dirac t,inferInstance,?_⟩
  ext1 B hB
  rw [rawPush_apply q h (Measure.dirac t),Measure.dirac_apply,Measure.dirac_apply' _ hB]
  rfl

def LargestRepresented {Y : Type*} (q : Tape→QuotientCarrier Y)
    (κ R : Measure (QuotientCarrier Y)) : Prop :=
  RawRepresented q R ∧ R≤κ ∧ ∀ σ,RawRepresented q σ→σ≤κ→σ≤R

theorem representable_of_noHit {Y : Type*} (q : Tape→QuotientCarrier Y)
    (h : RawTraceCompletion q)
    (recover : ∀ τ : Measure (QuotientCarrier Y),IsProbabilityMeasure τ→NoRawHit q τ→
      ∃ σ : Measure (QuotientCarrier Y),RawRepresented q σ ∧ σ≤τ ∧ σ≠0)
    (θ : Measure (QuotientCarrier Y)) [IsFiniteMeasure θ] (no : NoRawHit q θ) :
    RawRepresented q θ := by
  obtain ⟨R,rR,lR,gR⟩ := rawLargestRepresented_coded q h θ
  let _ : IsFiniteMeasure R := isFiniteMeasure_of_le θ lR
  let d := θ-R
  let _ : IsFiniteMeasure d := inferInstanceAs (IsFiniteMeasure (θ-R))
  have e : d+R=θ := Measure.sub_add_cancel_of_le lR
  by_cases zero : d=0
  · rw [zero,zero_add] at e
    exact e ▸ rR
  have h0 : d univ≠0 := fun hz=>zero (Measure.measure_univ_eq_zero.mp hz)
  have htop : d univ≠∞ := measure_ne_top _ _
  let p := (d univ)⁻¹ • d
  have hp : IsProbabilityMeasure p := ⟨by
    change (d univ)⁻¹ * d univ=1
    exact ENNReal.inv_mul_cancel h0 htop⟩
  have hle : d≤θ := Measure.sub_le
  have pn : NoRawHit q p := by
    intro T
    filter_upwards [no T] with r hr
    have d0 := nonpos_iff_eq_zero.mp ((hle _).trans (le_of_eq hr))
    change (d univ)⁻¹ * d (q '' vertical T.carrier r)=0
    rw [d0,mul_zero]
  obtain ⟨σ,rs,ls,ns⟩ := recover p hp pn
  let u := d univ • σ
  have urep : RawRepresented q u := rawRepresented_smul_of_finite q h rs _ htop
  have ul : u≤d := by
    intro B
    calc
      u B = d univ * σ B := rfl
      _ ≤ d univ * p B := by gcongr
      _ = d B := by
        change d univ * ((d univ)⁻¹ * d B)=d B
        rw [←mul_assoc,ENNReal.mul_inv_cancel h0 htop,one_mul]
  have un : u≠0 := by
    intro ez
    apply ns
    apply Measure.measure_univ_eq_zero.mp
    have z : u univ=0 := by simp [ez]
    exact (mul_eq_zero.mp (show d univ * σ univ=0 from z)).resolve_left h0
  have leθ : R+u≤θ := calc
    R+u≤R+d := add_le_add_right ul R
    _=d+R := add_comm _ _
    _=θ := e
  have leR : R+u≤R := gR _ (rawRepresented_add q h rR urep) leθ
  have uz : u≤0 := Measure.le_of_add_le_add_left (μ:=R) (by simpa only [add_zero] using leR)
  exact (un (le_antisymm uz (Measure.zero_le _))).elim

theorem represented_kills_commonD (ad : RawTapeDeterminacy) {Y : Type*}
    (q : Tape→QuotientCarrier Y) (count : ∀ y,(q⁻¹' {y}).Countable)
    (κ η σ : Measure (QuotientCarrier Y)) (ac : η ≪ κ) (σle : σ≤η) (sr : RawRepresented q σ)
    (T : RawHitTest) (D : Set (QuotientCarrier Y))
    (eq : ∀ᵐ r ∂fairHaar,SameModLaw κ (testImage q T r) D) : σ D=0 := by
  have sc : σ ≪ κ := fun _ h=>nonpos_iff_eq_zero.mp ((σle _).trans (le_of_eq (ac h)))
  obtain ⟨r,hr,h0⟩ := (eq.and (represented_raw_tests_null ad q count σ sr T)).exists
  exact (hr.absolutelyContinuous sc).measure_eq.symm.trans h0

theorem largest_commonD (ad : RawTapeDeterminacy) {Y : Type*}
    (q : Tape→QuotientCarrier Y) (count : ∀ y,(q⁻¹' {y}).Countable)
    (recover : ∀ τ : Measure (QuotientCarrier Y),IsProbabilityMeasure τ→NoRawHit q τ→
      ∃ σ : Measure (QuotientCarrier Y),RawRepresented q σ ∧ σ≤τ ∧ σ≠0)
    (κ η : Measure (QuotientCarrier Y)) [IsFiniteMeasure κ] [IsFiniteMeasure η]
    (ac : η ≪ κ) (T : RawHitTest) (best : ∀ U,testScore q κ U≤testScore q κ T)
    (D : Set (QuotientCarrier Y)) (eq : ∀ᵐ r ∂fairHaar,SameModLaw κ (testImage q T r) D) :
    LargestRepresented q η (η.restrict Dᶜ) := by
  refine ⟨representable_of_noHit q (rawTrace_of_tape_game ad q) recover _
    (tests_null_on_complement ad q κ T best D eq η ac),Measure.restrict_le_self,?_⟩
  intro σ sr sl B
  have z : σ D=0 := represented_kills_commonD ad q count κ η σ ac sl sr T D eq
  rw [Measure.restrict_apply (quotient_measurable B)]
  exact (measure_sdiff_null z).symm.trans_le (sl _)

theorem raw_compact_quota_iff (ad : RawTapeDeterminacy) {Y : Type*}
    (q : Tape→QuotientCarrier Y) (κ : Measure (QuotientCarrier Y)) (ρ : Measure Tape) [IsFiniteMeasure ρ] :
    (∀ K : Set Tape,IsCompact K→ρ K≤κ (q '' K)) ↔ rawPush q ρ≤κ := by
  constructor
  · intro h B
    let S := q⁻¹' B
    have hS := rawTapeDet_nullMeasurable ad ρ S
    obtain ⟨U,uS,um,ue⟩ := hS.exists_measurable_subset_ae_eq
    rw [rawPush_apply q (rawTrace_of_tape_game ad q) ρ,←measure_congr ue]
    by_contra! contra
    obtain ⟨K,kU,kc,kg⟩ := um.exists_lt_isCompact contra
    exact (not_lt_of_ge ((h K kc).trans (measure_mono fun _ ⟨t,ht,e⟩=>e ▸ uS (kU ht)))) kg
  · intro h K _
    calc
      ρ K≤ρ (q⁻¹' (q '' K)) := measure_mono (subset_preimage_image _ _)
      _=rawPush q ρ (q '' K) := (rawPush_apply q (rawTrace_of_tape_game ad q) ρ _).symm
      _≤κ (q '' K) := h _

#print axioms representable_of_noHit
#print axioms largest_commonD
#print axioms raw_compact_quota_iff
end
end InvariantsUniversality.Chapter8.MissingMass
