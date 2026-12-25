module
public import SuccessiveRootsPresentationsExact
public import RationalBasisTransportExact

@[expose] public section
namespace InvariantsUniversality.BorelCycles
open scoped Classical BigOperators LevelDivision.Code LevelDivision
open Function Set MeasureTheory Coordinates SuccessiveRoots LevelDivision LevelDivision.Code
noncomputable section

/-! §16.2.6, compatible rational and adic records. The target of the
comparison is algebraic. No measurable structure on it is needed. -/

variable {Y E : Type} [AddCommGroup E]

/-- The bracket [a] in the public localization model of ℚ ⊗ E. -/
def bracket (E : Type) [AddCommGroup E] : E →+ QEnvelope E :=
  (rationalInclude E).comp (QuotientAddGroup.mk' (torsionPart E))

theorem bracket_eq_iff (a b : E) :
    bracket E a = bracket E b ↔ a - b ∈ torsionPart E := by
  unfold bracket
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
    (rationalInclude_injective E).eq_iff]
  exact QuotientAddGroup.eq_iff_sub_mem

def wordValue (d : Y → E) : (Y →₀ ℚ) →ₗ[ℚ] QEnvelope E :=
  Finsupp.linearCombination ℚ (fun y => bracket E (d y))

@[simp] theorem wordValue_single (d : Y → E) (y : Y) (c : ℚ) :
    wordValue d (Finsupp.single y c) = c • bracket E (d y) :=
  Finsupp.linearCombination_single _ _ _

/-- P_d(E), on the actual product of rational words and E. -/
def records (d : Y → E) : AddSubgroup ((Y →₀ ℚ) × E) where
  carrier := {p | wordValue d p.1 = bracket E p.2}
  zero_mem' := by simp
  add_mem' := by
    intro p q hp hq
    change wordValue d p.1 = bracket E p.2 at hp
    change wordValue d q.1 = bracket E q.2 at hq
    change wordValue d (p.1 + q.1) = bracket E (p.2 + q.2)
    rw [map_add, map_add, hp, hq]
  neg_mem' := by
    intro p hp
    change wordValue d p.1 = bracket E p.2 at hp
    change wordValue d (-p.1) = bracket E (-p.2)
    rw [map_neg, map_neg, hp]

theorem mem_records (d : Y → E) (q : Y →₀ ℚ) (a : E) :
    (q,a) ∈ records d ↔ wordValue d q = bracket E a := Iff.rfl

theorem wordValue_integral (d : Y → E) (b : Y →₀ ℤ) :
    wordValue d (rationalCoeffs b) = bracket E (assemble d b) := by
  induction b using Finsupp.induction_linear with
  | zero => simp
  | add b c hb hc => rw [map_add, map_add, map_add, map_add, hb, hc]
  | single y z =>
    rw [rationalCoeffs, Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single,
      wordValue_single, assemble_single, map_zsmul]
    exact Int.cast_smul_eq_zsmul ℚ z _

/-- Extract the integral word at a proposed denominator. The test below
checks that the scaled coefficients are all integers. -/
def cleared (m : ℕ) (q : Y →₀ ℚ) : Y →₀ ℤ :=
  Finsupp.mapRange Rat.num (by simp) (m • q)

theorem exists_clearing (q : Y →₀ ℚ) :
    ∃ m : ℕ, 0 < m ∧ rationalCoeffs (cleared m q) = m • q := by
  obtain ⟨n,b,hb⟩ := rationalCoeffs_cleared q
  let m := (n+1).factorial
  have hm := Nat.factorial_pos (n+1)
  refine ⟨m,hm,?_⟩
  have h : m • q = rationalCoeffs b := by
    rw [← hb, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
    rw [show (m : ℚ) * fracScale n = 1 from mul_inv_cancel₀ (by exact_mod_cast hm.ne'),
      one_smul]
  unfold cleared
  rw [h]
  apply congrArg (rationalCoeffs (I := Y))
  ext y
  simp [rationalCoeffs]

theorem records_iff_cleared (d : Y → E) (q : Y →₀ ℚ) (a : E) :
    (q,a) ∈ records d ↔ ∃ m : ℕ, 0 < m ∧ rationalCoeffs (cleared m q) = m • q ∧
      assemble d (cleared m q) - m • a ∈ torsionPart E := by
  rw [mem_records]
  constructor
  · intro h
    obtain ⟨m,hm,hq⟩ := exists_clearing q
    refine ⟨m,hm,hq,?_⟩
    rw [← bracket_eq_iff, ← wordValue_integral, hq, map_nsmul, map_nsmul, h]
  · rintro ⟨m,hm,hq,h⟩
    rw [← bracket_eq_iff, ← wordValue_integral, hq, map_nsmul, map_nsmul] at h
    rw [← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ] at h
    exact smul_right_injective _ (Nat.cast_ne_zero.mpr hm.ne') h

section Borel
variable [MeasurableSpace E] [StandardBorelSpace E]
  [MeasurableSpace Y] [StandardBorelSpace Y] [LinearOrder Y] [Inhabited Y]

theorem scaled_measurable {A : Type} [AddCommGroup A] [MeasurableSpace A]
    (ha : Measurable (fun p : A × A => p.1 + p.2))
    (hn : Measurable (fun a : A => -a)) (m : ℕ) :
    Measurable (fun a : A => m • a) := by
  simpa only [Function.comp_def, id_eq, natCast_zsmul] using
    (zsmul_measurable_of_add_neg ha hn).comp
      ((measurable_const (a := (m : ℤ))).prodMk (measurable_id (α := A)))

theorem torsion_test_measurable (ha : Measurable (fun p : E × E => p.1 + p.2))
    (hn : Measurable (fun a : E => -a)) :
    MeasurableSet (torsionPart E : Set E) := by
  change MeasurableSet {a : E | ∃ m : ℕ, 0 < m ∧ m • a = 0}
  refine measurable_exists _ (fun m => ?_)
  exact (MeasurableSet.const (0 < m)).inter
    ((scaled_measurable ha hn m) (measurableSet_singleton (0 : E)))

omit [StandardBorelSpace E] [StandardBorelSpace Y] in
theorem assemble_measurable {d : Y → E} (hd : Measurable d)
    (ha : Measurable (fun p : E × E => p.1 + p.2))
    (hn : Measurable (fun a : E => -a)) :
    Measurable (assemble d : (Y →₀ ℤ) → E) := by
  let r (b : Y →₀ ℤ) : Raw Y ℤ := (canonicalCode b).val
  have hr : Measurable r := measurable_subtype_coe.comp canonicalCode_measurable
  let f (k : ℕ) (p : Raw Y ℤ) : E :=
    ∑ i : Fin k, (p.2 i.val).2 • d (p.2 i.val).1
  have hf (k : ℕ) : Measurable (f k) := by
    apply measurable_finset_sum_of_add ha
    intro i _
    exact (zsmul_measurable_of_add_neg ha hn).comp
      ((rawEntry_measurable i.val).snd.prodMk (hd.comp (rawEntry_measurable i.val).fst))
  have he (b : Y →₀ ℤ) : assemble d b = f (r b).1 (r b) := by
    conv_lhs => rw [← pack_canonicalCode b]
    change assemble d (pack (r b)) = _
    unfold pack f
    rw [map_sum]
    exact Finset.sum_congr rfl (fun i _ => assemble_single _ _ _)
  change Measurable (fun b : Y →₀ ℤ => assemble d b)
  simp_rw [he]
  exact (measurable_countable_cases _ measurable_fst f hf).comp hr

theorem scaled_word_measurable (hy : MeasurableSet {p : Y × Y | p.1 < p.2}) (m : ℕ) :
    Measurable (fun q : Y →₀ ℚ => m • q) := by
  simpa only [Function.comp_def, id_eq, natCast_zsmul] using
    (codedFinsupp_zsmul_measurable hy (C := ℚ)).comp
      ((measurable_const (a := (m : ℤ))).prodMk (measurable_id (α := Y →₀ ℚ)))

theorem cleared_measurable (hy : MeasurableSet {p : Y × Y | p.1 < p.2}) (m : ℕ) :
    Measurable (cleared (Y := Y) m) :=
  (finsupp_mapRange_measurable hy Rat.num (by simp) (measurable_of_countable _)).comp
    (scaled_word_measurable hy m)

/-- Borel compatibility, tested entirely in the original groups. -/
theorem records_measurable {d : Y → E} (hd : Measurable d)
    (hy : MeasurableSet {p : Y × Y | p.1 < p.2})
    (ha : Measurable (fun p : E × E => p.1 + p.2))
    (hn : Measurable (fun a : E => -a)) :
    MeasurableSet (records d : Set ((Y →₀ ℚ) × E)) := by
  let : StandardBorelSpace (Y →₀ ℚ) := codedFinsupp_standardBorel hy
  have e : (records d : Set ((Y →₀ ℚ) × E)) =
      {p | ∃ m : ℕ, 0 < m ∧ rationalCoeffs (cleared m p.1) = m • p.1 ∧
        assemble d (cleared m p.1) - m • p.2 ∈ torsionPart E} :=
    Set.ext (fun p => records_iff_cleared d p.1 p.2)
  rw [e]
  have mr : Measurable (rationalCoeffs : (Y →₀ ℤ) → (Y →₀ ℚ)) :=
    finsupp_mapRange_measurable hy (Int.castAddHom ℚ) (map_zero _) (measurable_of_countable _)
  refine measurable_exists _ (fun m => ?_)
  have mc := (cleared_measurable hy m).comp
    (measurable_fst : Measurable (Prod.fst : (Y →₀ ℚ) × E → _))
  have ms := (scaled_measurable ha hn m).comp
    (measurable_snd : Measurable (Prod.snd : (Y →₀ ℚ) × E → _))
  have mt := ha.comp (((assemble_measurable hd ha hn).comp mc).prodMk (hn.comp ms))
  simp only [sub_eq_add_neg]
  exact (MeasurableSet.const (0 < m)).inter ((measurableSet_eq_fun (mr.comp mc)
    ((scaled_word_measurable hy m).comp measurable_fst)).inter (mt (torsion_test_measurable ha hn)))

theorem records_borel {d : Y → E} (hd : Measurable d)
    (hy : MeasurableSet {p : Y × Y | p.1 < p.2})
    (ha : Measurable (fun p : E × E => p.1 + p.2))
    (hn : Measurable (fun a : E => -a)) :
    StandardBorelSpace (records d) ∧
      Measurable (fun p : records d × records d => p.1 + p.2) ∧
      Measurable (fun p : records d => -p) := by
  let : StandardBorelSpace (Y →₀ ℚ) := codedFinsupp_standardBorel hy
  have hq : Measurable (fun q : Y →₀ ℚ => -q) := by
    simpa only [Function.comp_def, id_eq, neg_one_zsmul] using
      (codedFinsupp_zsmul_measurable hy (C := ℚ)).comp
        ((measurable_const (a := (-1 : ℤ))).prodMk (measurable_id (α := Y →₀ ℚ)))
  have hm := (measurable_subtype_coe : Measurable (Subtype.val : records d → (Y →₀ ℚ) × E))
  exact ⟨(records_measurable hd hy ha hn).standardBorel,
    (((codedFinsupp_add_measurable hy).comp
      ((hm.fst.comp measurable_fst).prodMk (hm.fst.comp measurable_snd))).prodMk
      (ha.comp ((hm.snd.comp measurable_fst).prodMk (hm.snd.comp measurable_snd)))).subtype_mk,
    ((hq.comp hm.fst).prodMk (hn.comp hm.snd)).subtype_mk⟩

end Borel

/-- Keep an agreeing word, otherwise use exactly one letter with coefficient one. -/
def repair (d : Y → E) (s : E → Y) (q : Y →₀ ℚ) (a : E) : Y →₀ ℚ :=
  if (q,a) ∈ records d then q else Finsupp.single (s a) 1

theorem repair_of_mem {d : Y → E} (s : E → Y) {q : Y →₀ ℚ} {a : E}
    (h : (q,a) ∈ records d) : repair d s q a = q := ite_eq_left h

theorem repair_of_notMem {d : Y → E} (s : E → Y) {q : Y →₀ ℚ} {a : E}
    (h : (q,a) ∉ records d) : repair d s q a = Finsupp.single (s a) 1 := ite_eq_right h

theorem repair_mem {d : Y → E} {s : E → Y} (hs : RightInverse s d)
    (q : Y →₀ ℚ) (a : E) : (repair d s q a,a) ∈ records d := by
  by_cases h : (q,a) ∈ records d
  · rwa [repair_of_mem s h]
  rw [repair_of_notMem s h, mem_records, wordValue_single, one_smul, hs a]

theorem repair_measurable [MeasurableSpace E] [StandardBorelSpace E]
    [MeasurableSpace Y] [StandardBorelSpace Y] [LinearOrder Y] [Inhabited Y]
    {d : Y → E} {s : E → Y} (hd : Measurable d) (hs : Measurable s)
    (hy : MeasurableSet {p : Y × Y | p.1 < p.2})
    (ha : Measurable (fun p : E × E => p.1 + p.2))
    (hn : Measurable (fun a : E => -a)) :
    Measurable (fun p : (Y →₀ ℚ) × E => repair d s p.1 p.2) :=
  Measurable.piecewise (records_measurable hd hy ha hn) measurable_fst
    ((finsupp_single_measurable hy).comp ((hs.comp measurable_snd).prodMk measurable_const))

/-- The compatible subgroup and Borel retraction exist without a
prescribed order, choice of enumeration, or measurable quotient. -/
theorem compatible_records [MeasurableSpace E] [StandardBorelSpace E]
    [MeasurableSpace Y] [StandardBorelSpace Y]
    {d : Y → E} {s : E → Y} (hd : Measurable d) (hs : Measurable s)
    (hsec : RightInverse s d) (ha : Measurable (fun p : E × E => p.1 + p.2))
    (hn : Measurable (fun a : E => -a)) :
    ∃ m : MeasurableSpace (Y →₀ ℚ),
      letI := m
      StandardBorelSpace (Y →₀ ℚ) ∧ MeasurableSet (records d : Set ((Y →₀ ℚ) × E)) ∧
      StandardBorelSpace (records d) ∧
      Measurable (fun p : records d × records d => p.1 + p.2) ∧
      Measurable (fun p : records d => -p) ∧
      ∃ f : ((Y →₀ ℚ) × E) → records d, Measurable f ∧
        (∀ p : records d, f p.val = p) ∧
        (∀ p, (f p).val = (repair d s p.1 p.2, p.2)) := by
  let : LinearOrder Y := LinearOrder.lift' (embeddingReal Y) (measurableEmbedding_embeddingReal _).injective
  let : Inhabited Y := ⟨s 0⟩
  have hy : MeasurableSet {p : Y × Y | p.1 < p.2} :=
    (((measurable_embeddingReal _).comp measurable_fst).prodMk
      ((measurable_embeddingReal _).comp measurable_snd))
      (measurableSet_lt measurable_fst measurable_snd : MeasurableSet {p : ℝ × ℝ | p.1 < p.2})
  obtain ⟨std,add,neg⟩ := records_borel hd hy ha hn
  let f (p : (Y →₀ ℚ) × E) : records d := ⟨(repair d s p.1 p.2,p.2),repair_mem hsec p.1 p.2⟩
  refine ⟨inferInstance, codedFinsupp_standardBorel hy, records_measurable hd hy ha hn,
    std, add, neg, f, ((repair_measurable hd hs hy ha hn).prodMk measurable_snd).subtype_mk,
    ?_, fun _ => rfl⟩
  intro p
  exact Subtype.ext (Prod.ext (repair_of_mem s (show (p.val.1,p.val.2) ∈ records d from p.property)) rfl)

/-! Extension of compatibility by multilinearity. In the localized
groups we can clear denominators coordinate by coordinate. This avoids
putting a topology or measurable structure on a rationalization. -/

def letter (d : Y → E) (y : Y) : records d :=
  ⟨(Finsupp.single y 1, d y), by rw [mem_records, wordValue_single, one_smul]⟩

def wordProj (d : Y → E) : records d →ₗ[ℤ] (Y →₀ ℚ) :=
  (AddMonoidHom.mk' (fun p : records d => p.val.1) (fun _ _ => rfl)).toIntLinearMap

def adicProj (d : Y → E) : records d →ₗ[ℤ] E :=
  (AddMonoidHom.mk' (fun p : records d => p.val.2) (fun _ _ => rfl)).toIntLinearMap

theorem integral_letter_sum (d : Y → E) (b : Y →₀ ℤ) :
    (assemble (letter d) b).val = (rationalCoeffs b, assemble d b) := by
  change (records d).subtype (assemble (letter d) b) = _
  induction b using Finsupp.induction_linear with
  | zero => simp; rfl
  | add b c hb hc =>
    rw [map_add, map_add, map_add, map_add, hb, hc]
    rfl
  | single y z =>
    rw [assemble_single, map_zsmul, assemble_single, rationalCoeffs,
      Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single]
    exact Prod.ext (by
      change z • Finsupp.single y (1 : ℚ) = Finsupp.single y (z : ℚ)
      rw [Finsupp.smul_single, zsmul_eq_mul, mul_one]) rfl

/-- Every record has a positive multiple that is an integral sum of
letters. The second multiplier kills the residual torsion. -/
theorem record_multiple (d : Y → E) (p : records d) :
    ∃ m : ℤ, m ≠ 0 ∧ ∃ b : Y →₀ ℤ, m • p = assemble (letter d) b := by
  obtain ⟨m,hm,hq,n,hn,ht⟩ := (records_iff_cleared d p.val.1 p.val.2).mp p.property
  refine ⟨↑(n*m), Int.natCast_ne_zero.mpr (Nat.mul_pos hn hm).ne',
    n • cleared m p.val.1, ?_⟩
  rw [natCast_zsmul, mul_smul, map_nsmul]
  apply Subtype.ext
  change n • (m • p.val) = n • (assemble (letter d) (cleared m p.val.1)).val
  rw [integral_letter_sum, hq]
  rw [smul_sub] at ht
  exact Prod.ext rfl (sub_eq_zero.mp ht).symm

variable {r : ℕ}

theorem extend_on_multiples {A I : Fin r → Type} [∀ i, AddCommGroup (A i)]
    {D : Type} [AddCommGroup D] [Module ℚ D]
    (a : ∀ i, I i → A i)
    (span : ∀ i (x : A i), ∃ m : ℤ, m ≠ 0 ∧ ∃ c : I i →₀ ℤ, m • x = assemble (a i) c)
    (f g : MultilinearMap ℤ A D)
    (h : ∀ y : ∀ i, I i, f (fun i => a i (y i)) = g (fun i => a i (y i))) :
    ∀ x, f x = g x := by
  intro x
  choose m hm c hc using fun i => span i (x i)
  have hm' : (∏ i, m i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hm i)
  apply smul_right_injective D (show ((∏ i, m i : ℤ) : ℚ) ≠ 0 from Int.cast_ne_zero.mpr hm')
  simp only [Int.cast_smul_eq_zsmul]
  rw [← f.map_smul_univ, ← g.map_smul_univ]
  have hx (i : Fin r) : m i • x i = ∑ j ∈ (c i).support, c i j • a i j := by
    rw [hc]
    conv_lhs => rw [← Finsupp.sum_single (c i)]
    simp only [Finsupp.sum, map_sum, assemble_single]
  simp only [hx, f.map_sum_finset, g.map_sum_finset]
  apply Finset.sum_congr rfl
  intro y _
  rw [f.map_smul_univ, g.map_smul_univ, h]

open BorelTensors
variable {C Z : Type} [AddCommGroup C]

def wordCode (r : ℕ) (q : Y →₀ ℚ) : RationalMultilinearCode (Y →₀ ℚ) r :=
  (rationalMultilinearCodeEquiv _ _).symm ((MultilinearMap.mkPiRing ℚ (Fin r) q).restrictScalars ℤ)

theorem wordCode_measurable [MeasurableSpace Y] [StandardBorelSpace Y]
    [LinearOrder Y] [Inhabited Y] (hy : MeasurableSet {p : Y × Y | p.1 < p.2}) (r : ℕ) :
    Measurable (wordCode (Y := Y) r) := by
  have hm (a : Fin r → ℚ) : Measurable (fun q : Y →₀ ℚ => (∏ i, a i) • q) := by
    let c := ∏ i, a i
    have e : (fun q : Y →₀ ℚ => c • q) =
        Finsupp.mapRange (fun t : ℚ => c • t) (smul_zero c) := by
      funext q
      ext y
      rw [Finsupp.smul_apply, Finsupp.mapRange_apply]
    rw [show (∏ i, a i) = c from rfl, e]
    exact finsupp_mapRange_measurable hy _ _ (measurable_of_countable _)
  exact (Measurable.of_eval hm).subtype_mk

/-- Rational extension of the word table on letters, evaluated on the
word components of the inputs. -/
def wordForm (a : Z → C) (T : (Fin r → Z) → Y →₀ ℚ) :
    MultilinearMap ℤ (fun _ : Fin r => records a) (Y →₀ ℚ) :=
  (rationalWordForm (I := fun _ => Z) (fun z => wordCode r (T z))).compLinearMap
    (fun _ => wordProj a)

theorem wordForm_letter (a : Z → C) (T : (Fin r → Z) → Y →₀ ℚ) (z : Fin r → Z) :
    wordForm a T (fun i => letter a (z i)) = T z := by
  change rationalWordForm (I := fun _ => Z) (fun u => wordCode r (T u))
    (fun i => Finsupp.single (z i) 1) = _
  rw [rationalWordForm_single]
  change (∏ _ : Fin r, (1 : ℚ)) • T z = T z
  simp

theorem wordForm_measurable [MeasurableSpace C] [MeasurableSpace Z]
    [LinearOrder Z] [Inhabited Z] [MeasurableSpace Y] [StandardBorelSpace Y]
    [LinearOrder Y] [Inhabited Y] (hy : MeasurableSet {p : Y × Y | p.1 < p.2})
    (a : Z → C) {T : (Fin r → Z) → Y →₀ ℚ} (hT : Measurable T) :
    Measurable (wordForm a T) := by
  have ht := rationalWordForm_joint_measurable (I := fun _ : Fin r => Z)
    (fun z => wordCode r (T z)) ((wordCode_measurable hy r).comp hT)
    (codedFinsupp_add_measurable hy)
  have hw : Measurable (wordProj a) := measurable_subtype_coe.fst
  exact ht.comp (Measurable.of_eval fun i => hw.comp (measurable_pi_apply i))

def adicForm (a : Z → C) (b : MultilinearMap ℤ (fun _ : Fin r => C) E) :
    MultilinearMap ℤ (fun _ : Fin r => records a) E :=
  b.compLinearMap (fun _ => adicProj a)

theorem paired_compatible (a : Z → C) (d : Y → E)
    (b : MultilinearMap ℤ (fun _ : Fin r => C) E)
    (T : (Fin r → Z) → Y →₀ ℚ) (h : ∀ z, (T z, b (fun i => a (z i))) ∈ records d) :
    ∀ x, (wordForm a T x, adicForm a b x) ∈ records d := by
  let f := ((wordValue d).restrictScalars ℤ).compMultilinearMap (wordForm a T)
  let g := (bracket E).toIntLinearMap.compMultilinearMap (adicForm a b)
  refine extend_on_multiples (I := fun _ => Z) (fun _ => letter a)
    (fun _ => record_multiple a) f g ?_
  intro z
  change wordValue d (wordForm a T (fun i => letter a (z i))) = bracket E (b (fun i => a (z i)))
  rw [wordForm_letter]
  exact h z

/-- The map between the two actual record groups. -/
def pairedForm (a : Z → C) (d : Y → E)
    (b : MultilinearMap ℤ (fun _ : Fin r => C) E)
    (T : (Fin r → Z) → Y →₀ ℚ) (h : ∀ z, (T z, b (fun i => a (z i))) ∈ records d) :
    MultilinearMap ℤ (fun _ : Fin r => records a) (records d) :=
  ((wordForm a T).prod (adicForm a b)).codRestrict (records d).toIntSubmodule
    (paired_compatible a d b T h)

theorem pairedForm_measurable [MeasurableSpace C] [MeasurableSpace Z] [MeasurableSpace E]
    [LinearOrder Z] [Inhabited Z] [MeasurableSpace Y] [StandardBorelSpace Y]
    [LinearOrder Y] [Inhabited Y] (hy : MeasurableSet {p : Y × Y | p.1 < p.2})
    (a : Z → C) (d : Y → E) {b : MultilinearMap ℤ (fun _ : Fin r => C) E}
    (hb : Measurable b) {T : (Fin r → Z) → Y →₀ ℚ} (hT : Measurable T)
    (h : ∀ z, (T z, b (fun i => a (z i))) ∈ records d) :
    Measurable (pairedForm a d b T h) := by
  have hp : Measurable (adicProj a) := measurable_subtype_coe.snd
  have hm : Measurable (adicForm a b) :=
    hb.comp (Measurable.of_eval fun i => hp.comp (measurable_pi_apply i))
  exact ((wordForm_measurable hy a hT).prodMk hm).subtype_mk

end
end InvariantsUniversality.BorelCycles

#print axioms InvariantsUniversality.BorelCycles.bracket_eq_iff
#print axioms InvariantsUniversality.BorelCycles.wordValue_single
#print axioms InvariantsUniversality.BorelCycles.mem_records
#print axioms InvariantsUniversality.BorelCycles.wordValue_integral
#print axioms InvariantsUniversality.BorelCycles.exists_clearing
#print axioms InvariantsUniversality.BorelCycles.records_iff_cleared
#print axioms InvariantsUniversality.BorelCycles.scaled_measurable
#print axioms InvariantsUniversality.BorelCycles.torsion_test_measurable
#print axioms InvariantsUniversality.BorelCycles.assemble_measurable
#print axioms InvariantsUniversality.BorelCycles.scaled_word_measurable
#print axioms InvariantsUniversality.BorelCycles.cleared_measurable
#print axioms InvariantsUniversality.BorelCycles.records_measurable
#print axioms InvariantsUniversality.BorelCycles.records_borel
#print axioms InvariantsUniversality.BorelCycles.repair_of_mem
#print axioms InvariantsUniversality.BorelCycles.repair_of_notMem
#print axioms InvariantsUniversality.BorelCycles.repair_mem
#print axioms InvariantsUniversality.BorelCycles.repair_measurable
#print axioms InvariantsUniversality.BorelCycles.compatible_records
#print axioms InvariantsUniversality.BorelCycles.integral_letter_sum
#print axioms InvariantsUniversality.BorelCycles.record_multiple
#print axioms InvariantsUniversality.BorelCycles.extend_on_multiples
#print axioms InvariantsUniversality.BorelCycles.wordCode_measurable
#print axioms InvariantsUniversality.BorelCycles.wordForm_letter
#print axioms InvariantsUniversality.BorelCycles.wordForm_measurable
#print axioms InvariantsUniversality.BorelCycles.paired_compatible
#print axioms InvariantsUniversality.BorelCycles.pairedForm_measurable
