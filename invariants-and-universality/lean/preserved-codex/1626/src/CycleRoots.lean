module
public import CycleRecords
public import SuccessiveRootsNormalCodesExact

@[expose] public section
namespace InvariantsUniversality.BorelCycles
open scoped Classical LevelDivision.Code LevelDivision SuccessiveRoots
open Function MeasureTheory Coordinates SuccessiveRoots LevelDivision LevelDivision.Code
noncomputable section

/-! §16.2.6, the identification of H(U) with the compatible records.
Here U is exactly the torsion subgroup of E. Stage n of the public
successive roots presentation is stage n+1 in the printed formula. -/

variable {E : Type} [AddCommGroup E]

/-- Factorial tails, with the zeroth tail giving d. -/
def TailLaw (g : ℕ → Labels (torsionPart E) → E) : Prop :=
  ∀ n y, g n y = (y.1 n).val + (n+2) • g (n+1) y

variable {g : ℕ → Labels (torsionPart E) → E}

namespace RootRecords

theorem bracket_torsion (t : torsionPart E) : bracket E t.val = 0 := by
  rw [← map_zero (bracket E), bracket_eq_iff, sub_zero]
  exact t.property

/-- On passing to the rationalization the torsion correction vanishes. -/
theorem value_at (h : TailLaw g) (b : Free (torsionPart E)) (n : ℕ) :
    wordValue (g 0) (fracScale n • rationalCoeffs b) = bracket E (assemble (g n) b) := by
  induction n with
  | zero =>
    rw [show fracScale 0 = 1 by simp [fracScale], one_smul, wordValue_integral]
  | succ n ih =>
    have ht := assemble_twist (torsionPart E).subtype (g n) (g (n+1))
      (fun y => y.1 n) (n+2) (h n) b
    rw [ht, map_add, map_nsmul, AddSubgroup.subtype_apply, bracket_torsion, zero_add,
      fracScale_recurrence n, smul_assoc, map_nsmul] at ih
    exact smul_right_injective _ (Nat.cast_ne_zero.mpr (by omega : n+2 ≠ 0) :
      ((n+2 : ℕ) : ℚ) ≠ 0) (by simpa only [Nat.cast_smul_eq_nsmul] using ih)

def atStage (g : ℕ → Labels (torsionPart E) → E) (n : ℕ) :
    Stage (torsionPart E) →+ (Labels (torsionPart E) →₀ ℚ) × E :=
  AddMonoidHom.mk' (fun x : Stage (torsionPart E) =>
    (fracScale n • rationalCoeffs x.2, x.1.val + assemble (g n) x.2)) (by
    intro a b
    refine Prod.ext ?_ ?_
    · simp only [Prod.snd_add, Prod.fst_add, map_add, smul_add]
    · simp only [Prod.snd_add, Prod.fst_add, AddSubgroup.coe_add, map_add]
      abel)

theorem stage_mem (h : TailLaw g) (n : ℕ) (x : Stage (torsionPart E)) :
    atStage g n x ∈ records (g 0) := by
  change wordValue (g 0) (fracScale n • rationalCoeffs x.2) =
    bracket E (x.1.val + assemble (g n) x.2)
  rw [map_add, bracket_torsion, zero_add, value_at h]

theorem stage_step (h : TailLaw g) (n : ℕ) (x : Stage (torsionPart E)) :
    atStage g (n+1) (nextStage _ n x) = atStage g n x := by
  apply Prod.ext
  · change fracScale (n+1) • rationalCoeffs ((n+2) • x.2) =
      fracScale n • rationalCoeffs x.2
    rw [map_nsmul, fracScale_recurrence n, smul_assoc, smul_comm]
  · exact presentationStep_agree (torsionPart E).subtype g (fun n y => y.1 n) h n x

def toRecords (h : TailLaw g) : H (torsionPart E) →+ records (g 0) :=
  gluingHom (fun n => (atStage g n).codRestrict (records (g 0)) (stage_mem h n))
    (fun n x => Subtype.ext (stage_step h n x))

theorem toRecords_stage (h : TailLaw g) (n : ℕ) (x : Stage (torsionPart E)) :
    (toRecords h (fromStage _ n x)).val =
      (fracScale n • rationalCoeffs x.2, x.1.val + assemble (g n) x.2) := rfl

theorem toRecords_injective (h : TailLaw g) : Injective (toRecords h) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨n, ⟨t,b⟩, rfl⟩ := fromStage_exists x
  have hq := congrArg (fun z : records (g 0) => z.val.1) hx
  change fracScale n • rationalCoeffs b = 0 at hq
  have hb : b = 0 := by
    apply rationalCoeffs_injective
    apply smul_right_injective _ (fracScale_nonzero n)
    simpa only [map_zero, smul_zero] using hq
  subst b
  have ht := congrArg (fun z : records (g 0) => z.val.2) hx
  change t.val + assemble (g n) 0 = 0 at ht
  rw [map_zero, add_zero] at ht
  have hz : t = 0 := Subtype.ext ht
  subst t
  exact map_zero _

/-- Clear the denominators of the word. The adic difference at that
stage belongs to U precisely by the defining compatibility of records. -/
theorem toRecords_surjective (h : TailLaw g) : Surjective (toRecords h) := by
  rintro ⟨⟨q,a⟩,ha⟩
  obtain ⟨n,b,hb⟩ := rationalCoeffs_cleared q
  have hu : a - assemble (g n) b ∈ torsionPart E := by
    rw [← bracket_eq_iff, ← value_at h b, hb]
    exact ((mem_records (g 0) q a).mp ha).symm
  refine ⟨fromStage _ n (⟨_,hu⟩, b), Subtype.ext ?_⟩
  rw [toRecords_stage]
  exact Prod.ext hb (sub_add_cancel _ _)

end RootRecords

open RootRecords

/-- The map from the public direct limit to P_d(E) for d = g 0. -/
def rootRecordsEquiv (h : TailLaw g) : H (torsionPart E) ≃+ records (g 0) :=
  AddEquiv.ofBijective (toRecords h) ⟨toRecords_injective h, toRecords_surjective h⟩

theorem rootRecordsEquiv_base (h : TailLaw g) (t : torsionPart E) :
    (rootRecordsEquiv h (baseEmbed _ t)).val = (0,t.val) := by
  change (toRecords h (fromStage _ 0 (t,0))).val = _
  rw [toRecords_stage]
  simp

theorem rootRecordsEquiv_letter (h : TailLaw g) (n : ℕ) (y : Labels (torsionPart E)) :
    (rootRecordsEquiv h (rootLetter _ n y)).val = (Finsupp.single y (fracScale n),g n y) := by
  change (toRecords h (fromStage _ n (0,Finsupp.single y 1))).val = _
  rw [toRecords_stage]
  simp [rationalCoeffs, Finsupp.smul_single, assemble_single]

section Borel
variable [MeasurableSpace E]

theorem RootRecords.atStage_measurable [StandardBorelSpace (torsionPart E)]
    (hg : ∀ n, Measurable (g n)) (ha : Measurable (fun p : E × E => p.1 + p.2))
    (hn : Measurable (fun x : E => -x)) (n : ℕ) : Measurable (atStage g n) := by
  let c (z : ℤ) : ℚ := fracScale n • (z : ℚ)
  have hc : c 0 = 0 := by simp [c]
  have e : (fun b : Free (torsionPart E) => fracScale n • rationalCoeffs b) =
      Finsupp.mapRange c hc := by
    funext b
    ext y
    rw [Finsupp.smul_apply, Finsupp.mapRange_apply]
    rfl
  have mr : Measurable (fun b : Free (torsionPart E) => fracScale n • rationalCoeffs b) := by
    rw [e]
    exact finsupp_mapRange_measurable (labels_measurable_lt _) _ _ (measurable_of_countable _)
  exact (mr.comp measurable_snd).prodMk
    (ha.comp ((measurable_subtype_coe.comp measurable_fst).prodMk
      ((assemble_measurable (hg n) ha hn).comp measurable_snd)))

/-- The normal packet gives a Borel stage at which to evaluate the map.
The inverse is Borel by injectivity between standard Borel spaces. -/
theorem rootRecords_bimeasurable [StandardBorelSpace E] (h : TailLaw g)
    (hg : ∀ n, Measurable (g n)) (ha : Measurable (fun p : E × E => p.1 + p.2))
    (hn : Measurable (fun x : E => -x)) :
    letI : StandardBorelSpace (torsionPart E) := (torsion_test_measurable ha hn).standardBorel
    Measurable (rootRecordsEquiv h) ∧ Measurable (rootRecordsEquiv h).symm := by
  let : StandardBorelSpace (torsionPart E) := (torsion_test_measurable ha hn).standardBorel
  have ma : Measurable (fun p : torsionPart E × torsionPart E => p.1 + p.2) :=
    (ha.comp ((measurable_subtype_coe.comp measurable_fst).prodMk
      (measurable_subtype_coe.comp measurable_snd))).subtype_mk
  have mn : Measurable (fun t : torsionPart E => -t) :=
    (hn.comp measurable_subtype_coe).subtype_mk
  let : StandardBorelSpace (H (torsionPart E)) := h_standardBorel ma mn
  let : StandardBorelSpace (records (g 0)) :=
    (records_borel (hg 0) (labels_measurable_lt _) ha hn).1
  let u (x : H (torsionPart E)) := (normalEquiv x).val
  have mu : Measurable u := measurable_subtype_coe.comp normalEquiv_measurable
  have mf : Measurable (rootRecordsEquiv h) := by
    have mp := measurable_countable_cases (fun x => (u x).1) mu.fst
      (fun n x => atStage g n (u x).2)
      (fun n => (atStage_measurable hg ha hn n).comp mu.snd)
    have eq : (fun x => (rootRecordsEquiv h x).val) =
        fun x => atStage g (u x).1 (u x).2 := by
      funext x
      exact congrArg (fun z => (rootRecordsEquiv h z).val) (normalEquiv_value x).symm
    rw [← eq] at mp
    exact mp.subtype_mk
  refine ⟨mf, (mf.measurableEmbedding (rootRecordsEquiv h).injective).measurable_comp_iff.mp ?_⟩
  rw [show (rootRecordsEquiv h) ∘ (rootRecordsEquiv h).symm = id from
    funext (rootRecordsEquiv h).apply_symm_apply]
  exact measurable_id

end Borel

#print axioms rootRecordsEquiv
#print axioms rootRecordsEquiv_base
#print axioms rootRecordsEquiv_letter
#print axioms rootRecords_bimeasurable
end
end InvariantsUniversality.BorelCycles
