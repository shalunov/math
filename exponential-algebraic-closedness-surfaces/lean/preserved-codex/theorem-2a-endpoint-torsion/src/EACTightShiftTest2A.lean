module
public import EACTightShiftCoset2A
public import EACTightDerivLift2A
public import EACTightResidueRows2A

/-!
# Theorem 2A. The derivative criterion for a fixed translate

One integral separator handles an element with logarithmic derivative
in the endpoint span. Two separators handle a line with nonrational
slope. The conclusion concerns fixed translates of the original span.
-/
@[expose] public section
noncomputable section
open Set Filter
namespace EAC.Theorem2A
variable {ι : Type} {n : ℕ} {a : Vec n} {U : Ultrafilter ι}

abbrev ld (D : Derivation ℚ ℂ ℂ) (z : Ultra U) := liftDeriv U D z / z

theorem shift_separator {z w : Ultra U} (hz : z ≠ 0) (hw : w ≠ 0)
    (cz : ControlsD U z) (cw : ControlsD U w) {u v : algSamples U}
    (A : Submodule ℚ (algSamples U)) (hu : u ∉ A) (hv : v ∈ A)
    (q : Fin n → algSamples U)
    (h : ∀ D : Derivation ℚ ℂ ℂ, u • ld D z + v • ld D w =
      ∑ j, q j • ld D (endpt U (a j))) : InShift a z := by
  let y : Option (Option (Fin n)) → Ultra U
    | none => z
    | some none => w
    | some (some j) => endpt U (a j)
  let c : Option (Option (Fin n)) → algSamples U
    | none => u
    | some none => v
    | some (some j) => -q j
  have hy : ∀ i, y i ≠ 0
    | none => hz
    | some none => hw
    | some (some j) => endpt_ne _ _
  have cy : ∀ i, ControlsD U (y i)
    | none => cz
    | some none => cw
    | some (some j) => ControlsD.const _ _
  have hrel : ∀ D : Derivation ℚ ℂ ℂ, ∑ i, c i • ld D (y i) = 0 := by
    intro D
    simp only [Fintype.sum_option,c,y,neg_smul,Finset.sum_neg_distrib,← add_assoc,h D,
      add_neg_cancel]
  obtain ⟨b,hb,hb₀,hb'⟩ := character_from_log_relation hy c
    (transfer_log_relation cy c hrel) none A hu
  have he := hb₀ (some none) hv
  simp only [Fintype.prod_option,he,y,zpow_zero,one_mul] at hb'
  exact shift_from_character hb (fun j => b (some (some j))) (algSamples_closed hb')

theorem inShift_of_log_span {z : Ultra U} (hz : z ≠ 0) (cz : ControlsD U z)
    (q : Fin n → algSamples U)
    (h : ∀ D : Derivation ℚ ℂ ℂ, ld D z = ∑ j, q j • ld D (endpt U (a j))) :
    InShift a z := by
  apply shift_separator hz hz cz cz (u := 1) (v := 0) ⊥ (by simp) (by simp) q
  simpa only [one_smul,zero_smul,add_zero]

theorem inShift_twice {z w : Ultra U} (hz : z ≠ 0) (hw : w ≠ 0)
    (cz : ControlsD U z) (cw : ControlsD U w) {s : algSamples U}
    (hs : ∀ r : ℚ, s ≠ r) (q : Fin n → algSamples U)
    (h : ∀ D : Derivation ℚ ℂ ℂ, ld D z = s • ld D w +
      ∑ j, q j • ld D (endpt U (a j))) : InShift a z ∧ InShift a w := by
  have ha : (1 : algSamples U) ∉ (ℚ ∙ (-s)) := by
    intro he
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp he
    have h0 : r ≠ 0 := by rintro rfl; simp at hr
    apply hs (-r⁻¹)
    have ht := congrArg (fun x : algSamples U => r⁻¹ • x) hr
    rw [inv_smul_smul₀ h0,Rat.smul_def,mul_one] at ht
    rw [Rat.cast_neg,← ht,neg_neg]
  have hb : -s ∉ (ℚ ∙ (1 : algSamples U)) := by
    intro he
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp he
    apply hs (-r)
    rw [Rat.smul_def,mul_one] at hr
    rw [Rat.cast_neg,hr,neg_neg]
  have he (D : Derivation ℚ ℂ ℂ) : (1 : algSamples U) • ld D z + (-s) • ld D w =
      ∑ j, q j • ld D (endpt U (a j)) := by
    rw [one_smul,neg_smul,h D,add_comm (s • _),add_assoc,add_neg_cancel,add_zero]
  exact ⟨shift_separator hz hw cz cw _ ha (Submodule.mem_span_singleton_self _) q he,
    shift_separator hw hz cw cz _ hb (Submodule.mem_span_singleton_self _) q
      (fun D => (add_comm _ _).trans (he D))⟩

theorem inShift_sampleExp_of_equal_dlog {f : ι → ℂ} {z : Ultra U}
    (hf : ∀ᶠ i in (U : Filter ι), f i ∈ Gamma a) (hz : z ≠ 0) (cz : ControlsD U z)
    (h : ∀ D : Derivation ℚ ℂ ℂ, ld D (sampleExp U f) = ld D z) :
    InShift a (sampleExp U f) := by
  obtain ⟨q,hq⟩ := sample_log_span hf
  obtain ⟨c,hc,he⟩ := inShift_of_log_span hz cz q (a := a)
    (fun D => (h D).symm.trans (hq D))
  refine ⟨c,hc,?_⟩
  have hg : ∀ᶠ i in (U : Filter ι), (f - (fun _ => c : ι → ℂ)) i ∈ Gamma a :=
    hf.mono fun _ hi => (Gamma a).sub_mem hi hc
  have ht : sampleExp U (f - (fun _ => c : ι → ℂ)) ∈ algSamples U := by
    apply sampled_algebraic_of_derivations hg
    intro D
    rw [sampleExp_sub,dlog_div _ (sampleExp_ne_zero _ _) (sampleExp_ne_zero _ _)]
    change ld D (sampleExp U f) - ld D (endpt U c) = 0
    rw [h D]
    unfold ld
    rw [← dlog_div _ hz (endpt_ne U c)]
    have hc' : liftDeriv U D (z / endpt U c) = 0 := (liftDeriv U D).map_algebraMap ⟨_,he⟩
    rw [hc',zero_div]
  rw [sampleExp_sub] at ht
  exact ht

end EAC.Theorem2A
end
