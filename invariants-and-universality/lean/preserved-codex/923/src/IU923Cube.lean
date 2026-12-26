import IU923Free
import IU491FreeBits

/-! Transport the free-bit theorem from a single Cantor sequence to the
actual indexed array, including the product probability law and the column
for each pair of row and subrow indices. -/

open Set MeasureTheory ProbabilityTheory
open InvariantsUniversality.RowPermutation InvariantsUniversality.JPCube

namespace IU923

def flat (x : W) (n : ℕ) : Bool := x n.unpair.1 n.unpair.2

def unflat (x : Cantor) (i j : ℕ) : Bool := x (Nat.pair i j)

theorem unflat_flat (x : W) : unflat (flat x) = x := by
  funext i j
  simp [unflat, flat]

theorem flat_unflat (x : Cantor) : flat (unflat x) = x := by
  funext n
  simp [unflat, flat]

theorem continuous_flat : Continuous flat :=
  continuous_pi fun _ => continuous_apply_apply _ _

theorem continuous_unflat : Continuous unflat :=
  continuous_pi fun _ => continuous_pi fun _ => continuous_apply _

def flatHomeomorph : W ≃ₜ Cantor where
  toFun := flat
  invFun := unflat
  left_inv := unflat_flat
  right_inv := flat_unflat
  continuous_toFun := continuous_flat
  continuous_invFun := continuous_unflat

private noncomputable abbrev coinLaw : Measure Bool :=
  bernoulliMeasure true false ⟨1/2, by constructor <;> norm_num⟩

private noncomputable abbrev bitLaw : Measure Cantor :=
  Measure.infinitePi (fun _ : ℕ => coinLaw)

private theorem flat_law : μ.map flat = bitLaw := by
  let e := (MeasurableEquiv.curry ℕ ℕ Bool).symm
  let r : (ℕ × ℕ → Bool) → Cantor := fun z j => z j.unpair
  have hr : Measurable r := .of_eval fun _ => measurable_pi_apply _
  have hμ : μ.map e = Measure.infinitePi (fun _ : ℕ × ℕ => coinLaw) :=
    Measure.infinitePi_map_curry_symm (fun _ _ : ℕ => coinLaw)
  change μ.map (r ∘ e) = _
  rw [← Measure.map_map hr e.measurable, hμ]
  exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ × ℕ => coinLaw)
    Nat.pairEquiv.symm.injective

private def shift (a x : Cantor) : Cantor := fun i => if a i then !x i else x i

private theorem measurable_shift (a : Cantor) : Measurable (shift a) :=
  .of_eval fun i => (measurable_of_finite (fun b : Bool => if a i then !b else b)).comp
    (measurable_pi_apply i)

private theorem coin_shift (a : Bool) :
    coinLaw.map (fun b => if a then !b else b) = coinLaw := by
  let p : unitInterval := ⟨1/2, by constructor <;> norm_num⟩
  have hp : unitInterval.symm p = p := Subtype.ext (by norm_num [p, unitInterval.symm])
  change (bernoulliMeasure true false p).map _ = bernoulliMeasure true false p
  rw [map_bernoulliMeasure]
  cases a
  · rfl
  · simp only [bernoulliMeasure_def, hp]
    exact add_comm _ _

private theorem bitLaw_shift (a : Cantor) : bitLaw.map (shift a) = bitLaw := by
  let f (i : ℕ) (b : Bool) := if a i then !b else b
  have hf (i) : Measurable (f i) := measurable_of_finite _
  refine (Measure.infinitePi_map_pi (fun _ : ℕ => coinLaw) hf).trans ?_
  have h : (fun i => coinLaw.map (f i)) = (fun _ : ℕ => coinLaw) :=
    funext fun i => coin_shift (a i)
  rw [h]

/-- Uniqueness of the translation-invariant probability, obtained by
integrating the event that the pointwise XOR belongs to s in both orders. -/
private theorem bitLaw_eq_haar : bitLaw = fairHaar := by
  ext s hs
  let g : Cantor × Cantor → Cantor := fun z => shift z.1 z.2
  have hg : Measurable g := by
    refine .of_eval fun i => ?_
    have hm : Measurable (fun z : Cantor × Cantor => (z.1 i, z.2 i)) :=
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd)
    exact (measurable_of_finite (fun p : Bool × Bool => if p.1 then !p.2 else p.2)).comp hm
  have comm (x y : Cantor) : shift x y = shift y x := by
    funext i
    unfold shift
    cases x i <;> cases y i <;> rfl
  have h₁ (x : Cantor) : bitLaw (Prod.mk x ⁻¹' (g ⁻¹' s)) = bitLaw s := by
    change bitLaw (shift x ⁻¹' s) = _
    rw [← Measure.map_apply (measurable_shift x) hs, bitLaw_shift]
  have h₂ (y : Cantor) : fairHaar ((fun x => (x, y)) ⁻¹' (g ⁻¹' s)) = fairHaar s := by
    have e : (fun x => (x, y)) ⁻¹' (g ⁻¹' s) = shift y ⁻¹' s :=
      Set.ext fun x => show shift x y ∈ s ↔ shift y x ∈ s by rw [comm]
    rw [e, ← Measure.map_apply (measurable_shift y) hs]
    exact congrArg (fun ν : Measure Cantor => ν s) (fairHaar_translate y)
  have h := (Measure.prod_apply (μ := fairHaar) (ν := bitLaw) (hs.preimage hg)).symm.trans
    (Measure.prod_apply_symm (hs.preimage hg))
  simpa only [h₁, h₂, lintegral_const, measure_univ, mul_one] using h

theorem map_flat : μ.map flat = fairHaar := flat_law.trans bitLaw_eq_haar

theorem map_unflat : fairHaar.map unflat = μ :=
  (flatHomeomorph.toMeasurableEquiv.map_apply_eq_iff_map_symm_apply_eq.mp map_flat).symm

theorem fairHaar_unflat (A : Set W) : fairHaar (unflat ⁻¹' A) = μ A :=
  (flatHomeomorph.symm.toMeasurableEquiv.map_apply (μ := fairHaar) A).symm.trans
    (congrArg (fun ν : Measure W => ν A) map_unflat)

/-- One column for each row i and each subrow m. -/
def col (n : ℕ) : ℕ := Nat.pair n.unpair.1 n.unpair.2.unpair.1

theorem col_computable : Computable col :=
  Computable.encode.comp ((Computable.fst.comp Computable.unpair).pair
    (Computable.fst.comp (Computable.unpair.comp (Computable.snd.comp Computable.unpair))))

theorem col_infinite : ColumnInfinite col := by
  intro j
  let p (k : ℕ) := Nat.pair j.unpair.1 (Nat.pair j.unpair.2 k)
  have hp : Function.Injective p := fun _ _ h =>
    (Nat.pair_eq_pair.mp (Nat.pair_eq_pair.mp h).2).2
  refine (Set.infinite_range_of_injective hp).mono ?_
  rintro _ ⟨k, rfl⟩
  simp [col, p]

noncomputable def cubeQ (a : Cantor) (F : Set ℕ) : Q :=
  fun i j => assignment a F (Nat.pair i j)

theorem cubeQ_legal (a : Cantor) {F : Set ℕ} (h : LocalFree col F) :
    legal (cubeQ a F) := by
  classical
  intro i m
  let p (k : ℕ) := Nat.pair i (Nat.pair m k)
  apply Set.Infinite.of_image p
  refine (h (Nat.pair i m)).mono ?_
  rintro n ⟨hn, he⟩
  change Nat.pair n.unpair.1 n.unpair.2.unpair.1 = Nat.pair i m at he
  have e : p n.unpair.2.unpair.2 = n := by
    obtain ⟨h₁, h₂⟩ := Nat.pair_eq_pair.mp he
    simp only [p, ← h₁, ← h₂, Nat.pair_unpair]
  refine ⟨n.unpair.2.unpair.2, ?_, e⟩
  change assignment a F (p n.unpair.2.unpair.2) = none
  simp [e, assignment, hn]

theorem fits_cubeQ_iff (a : Cantor) (F : Set ℕ) (x : W) :
    fits (cubeQ a F) x ↔ flat x ∈ cube a F := by
  classical
  constructor
  · intro hx n hn
    exact hx _ _ (a n) (by simp [cubeQ, assignment, hn])
  · intro hx i j b h
    by_cases hf : Nat.pair i j ∈ F
    · simp [cubeQ, assignment, hf] at h
    · have hb : a (Nat.pair i j) = b := by simpa [cubeQ, assignment, hf] using h
      simpa [flat, hb] using hx _ hf

/-- The effective free-bit theorem on the original array with its actual
probability law. The output encodes fixed bits and the free mask together. -/
theorem physical_cube {A : Set W} (hA : LightfaceDelta11 (unflat ⁻¹' A))
    (h : ¬IsMeagre A ∨ 0 < μ A) :
    ∃ q : Q, legal q ∧ Hyperarithmetic (fun n => q n.unpair.1 n.unpair.2) ∧
      ∀ x, fits q x → x ∈ A := by
  have ht := (printed_free_bits_4_9_1 col_infinite).2 hA
    (recursiveColumns_of_computable col_computable)
  have hc : ∃ a F, LocalFree col F ∧ cube a F ⊆ unflat ⁻¹' A ∧
      Hyperarithmetic (assignment a F) := by
    rcases h with hm | hp
    · apply ht.1
      intro he
      have h' : IsMeagre (flat ⁻¹' (unflat ⁻¹' A)) :=
        he.preimage_of_isOpenMap continuous_flat flatHomeomorph.isOpenMap
      have e : flat ⁻¹' (unflat ⁻¹' A) = A := by ext x; simp [unflat_flat]
      exact hm (e ▸ h')
    · exact ht.2 (by rwa [fairHaar_unflat])
  obtain ⟨a, F, hf, hs, ha⟩ := hc
  refine ⟨cubeQ a F, cubeQ_legal a hf, ?_, ?_⟩
  · simpa only [cubeQ, Nat.pair_unpair] using ha
  · intro x hx
    have hx' : unflat (flat x) ∈ A := hs ((fits_cubeQ_iff a F x).mp hx)
    rwa [unflat_flat] at hx'

end IU923
