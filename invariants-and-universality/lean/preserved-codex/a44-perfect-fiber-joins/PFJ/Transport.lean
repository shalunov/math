import PFJ.Removal
import PFJ.TuringLocalization
import PFJ.Bridge

/-!
# From a fixed-address test to actual degree meets

The intermediate bound may use every address in the finite sample.
The relation is Borel by the oracle enumeration of common computations.
After transporting it to the joint law, we discard the private addresses.
-/

noncomputable section
open MeasureTheory Function Set
open scoped Classical
open InvariantsUniversality.JPCube (Cantor)
open InvariantsUniversality.Chapter8.DegreeObstructions
open IUA41
open Martin.Computability

namespace PFJ

variable {m : ℕ}

/-- The intermediate conclusion of the edge argument for fixed addresses.
The output is allowed to depend on all addresses at this step only. -/
def LowerTest (a b : Degree) (S T : Finset (Fin m)) (x z : Fin m → Cantor) : Prop :=
  ∀ d, d ≼ face a (S.image x) → d ≼ face b (T.image x) →
    d ≼ face (face a ((S ∩ T).image x)) (Finset.univ.image z)

theorem common_degree_iff {u v w : Cantor} :
    (∀ d, d ≼ actualDegree u → d ≼ actualDegree v → d ≼ actualDegree w) ↔
      (∀ r, Reduces r u → Reduces r v → Reduces r w) := by
  refine ⟨?_, Removal.common_to_degree⟩
  intro h r
  simpa only [kh_reduce, below_real] using h (actualDegree r)

private theorem nested_face (a : Degree) (S T : Finset Cantor) :
    face (face a S) T = dj (face a S) (face a T) := by
  apply below_ext
  intro c
  simp only [dj_below, face_below]
  exact ⟨fun h => ⟨h.1, h.1.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩

/-- This Borel test quantifies over every actual lower degree, using
representatives of the finite faces and enumerating oracle outputs. -/
theorem measurable_lowerTest {Γ : Type*} [MeasurableSpace Γ] (a b : Degree)
    (S T : Finset (Fin m)) {x z : Γ → Fin m → Cantor}
    (hx : Measurable x) (hz : Measurable z) :
    MeasurableSet {t | LowerTest a b S T (x t) (z t)} := by
  obtain ⟨U, hU, hu⟩ := measurable_face_rep hx a S
  obtain ⟨V, hV, hv⟩ := measurable_face_rep hx b T
  obtain ⟨C, hC, hc⟩ := measurable_face_rep hx a (S ∩ T)
  obtain ⟨R, hR, hr⟩ := measurable_face_rep hz a Finset.univ
  have hp : Measurable (fun t => pair (C t) (R t)) :=
    (cont_pair continuous_fst continuous_snd).measurable.comp (hC.prodMk hR)
  convert TuringLocalization.measurable_common hU hV hp using 1
  ext t
  simp only [mem_ofPred_eq, LowerTest, nested_face]
  simp only [← hu, ← hv, ← hc, ← hr, dj_real]
  exact common_degree_iff

section Joint

variable {Ω : Type*} [MeasurableSpace Ω]

theorem lowerTest_joint (ν : Measure Ω) [IsProbabilityMeasure ν]
    (X : Ω → Cantor → Cantor) (hX : Measurable (uncurry X))
    (S T : Finset (Fin m)) {a b : Degree}
    (hTest : ∀ z : Fin m → Cantor, Injective z → ∀ᵐ w ∂ν, LowerTest a b S T (X w ∘ z) z) :
    ∀ᵐ t ∂joint ν m, LowerTest a b S T (X t.1 ∘ t.2) t.2 := by
  have hY : Measurable (fun t : Ω × (Fin m → Cantor) => X t.1 ∘ t.2) :=
    Measurable.of_eval fun i => hX.comp (measurable_fst.prodMk
      ((measurable_pi_apply i).comp measurable_snd))
  have hm := measurable_lowerTest a b S T hY measurable_snd
  obtain ⟨_, hinj⟩ := (Measure.ae_ae_of_ae_prod (ae_injective_addresses ν m)).exists
  apply (Measure.ae_prod_iff_ae_ae hm).mpr
  apply (Measure.ae_ae_comm (p := fun w z => LowerTest a b S T (X w ∘ z) z) hm).mpr
  exact hinj.mono hTest

/-- The greatest lower bound is taken in the entire degree order. -/
theorem meet_transfer (ν : Measure Ω) [IsProbabilityMeasure ν]
    (X : Ω → Cantor → Cantor) (hX : Measurable (uncurry X))
    (hx : ∀ w z, actualDegree z ≼ actualDegree (X w z)) (S T : Finset (Fin m))
    {a b : Degree} (hab : a ≼ b)
    (hTest : ∀ z : Fin m → Cantor, Injective z → ∀ᵐ w ∂ν, LowerTest a b S T (X w ∘ z) z) :
    ∀ᵐ t ∂joint ν m, Meet (face a (S.image (X t.1 ∘ t.2))) (face b (T.image (X t.1 ∘ t.2)))
      (face a ((S ∩ T).image (X t.1 ∘ t.2))) := by
  filter_upwards [lowerTest_joint ν X hX S T hTest,
    remove_all_addresses ν X hX S T hab hx] with t ht hr
  intro d
  constructor
  · intro hd
    exact ⟨hd.trans (mono_face (Below.refl _) (Finset.image_mono _ Finset.inter_subset_left)),
      hd.trans (mono_face hab (Finset.image_mono _ Finset.inter_subset_right))⟩
  · rintro ⟨hs, ht'⟩
    exact hr d hs ht' (ht d hs ht')

/-- The ordered test can also be supplied with the two faces exchanged. -/
theorem meet_transfer_flip (ν : Measure Ω) [IsProbabilityMeasure ν]
    (X : Ω → Cantor → Cantor) (hX : Measurable (uncurry X))
    (hx : ∀ w z, actualDegree z ≼ actualDegree (X w z)) (S T : Finset (Fin m))
    {a b : Degree} (hab : a ≼ b)
    (hTest : ∀ z : Fin m → Cantor, Injective z → ∀ᵐ w ∂ν, LowerTest a b T S (X w ∘ z) z) :
    ∀ᵐ t ∂joint ν m, Meet (face b (S.image (X t.1 ∘ t.2))) (face a (T.image (X t.1 ∘ t.2)))
      (face a ((S ∩ T).image (X t.1 ∘ t.2))) := by
  filter_upwards [meet_transfer ν X hX hx T S hab hTest] with t ht
  rw [Finset.inter_comm]
  exact fun d => (ht d).trans and_comm

/-- It suffices to verify only the ordered admissible flag cases. -/
theorem meet_transfer_flags (ν : Measure Ω) [IsProbabilityMeasure ν]
    (X : Ω → Cantor → Cantor) (hX : Measurable (uncurry X))
    (hx : ∀ w z, actualDegree z ≼ actualDegree (X w z)) {a b : Degree} (hab : a ≼ b)
    {k : ℕ}
    (hTest : ∀ (S T : Finset (Fin m)) (e f : Bool), e ≤ f →
      (e = true ∨ S.card < k) → (f = true ∨ T.card < k) →
      ∀ z : Fin m → Cantor, Injective z → ∀ᵐ w ∂ν,
        LowerTest (flagBase a b e) (flagBase a b f) S T (X w ∘ z) z)
    (S T : Finset (Fin m)) (e f : Bool) (he : e = true ∨ S.card < k)
    (hf : f = true ∨ T.card < k) :
    ∀ᵐ t ∂joint ν m, Meet (D a b (S.image (X t.1 ∘ t.2)) e)
      (D a b (T.image (X t.1 ∘ t.2)) f) (D a b ((S ∩ T).image (X t.1 ∘ t.2)) (e && f)) := by
  cases e <;> cases f
  · exact meet_transfer ν X hX hx S T (Below.refl a) (hTest S T false false le_rfl he hf)
  · exact meet_transfer ν X hX hx S T hab (hTest S T false true (by decide) he hf)
  · exact meet_transfer_flip ν X hX hx S T hab (hTest T S false true (by decide) hf he)
  · exact meet_transfer ν X hX hx S T (Below.refl b) (hTest S T true true le_rfl he hf)

end Joint
end PFJ
