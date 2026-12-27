import A21WeakPolish
open Set Filter MeasureTheory Function
open scoped ENNReal Topology symmDiff
set_option linter.style.haveILetI false
noncomputable section
namespace A21Weak
variable {X : Type*} [MeasurableSpace X]
def AEPair.inv {μ : Measure X} (T : AEPair μ) : AEPair μ :=
  ⟨T.g,T.f,T.mg,T.mf,T.right,T.left⟩
def aeInverse {μ : Measure X} : AeAut μ → AeAut μ :=
  Quotient.map AEPair.inv (by
    intro T S h
    change (T.f =ᵐ[μ] S.f) ∧ (T.g =ᵐ[μ] S.g) at h
    exact ⟨h.2,h.1⟩)
theorem aeInverse_mk {μ : Measure X} (T : AEPair μ) :
    aeInverse (Quotient.mk _ T) = Quotient.mk _ T.inv := rfl
theorem aeWeakRead_inv {μ : Measure X} (p : MeasEvent X × MeasEvent X) (q : AeAut μ) :
    aeWeakRead μ p (aeInverse q) = aeWeakRead μ p.swap q := by
  refine Quotient.inductionOn q ?_
  intro T
  change μ.real (p.2.1 ∩ T.g ⁻¹' p.1.1) = μ.real (p.1.1 ∩ T.f ⁻¹' p.2.1)
  have H : (T.f ⁻¹' (p.2.1 ∩ T.g ⁻¹' p.1.1)) =ᵐ[μ] (p.1.1 ∩ T.f ⁻¹' p.2.1) := by
    filter_upwards [T.left] with x hx
    change T.g (T.f x) = x at hx
    change (T.f x ∈ p.2.1 ∧ T.g (T.f x) ∈ p.1.1) =
      (x ∈ p.1.1 ∧ T.f x ∈ p.2.1)
    rw [hx, and_comm]
  rw [measureReal_def, measureReal_def, ← measure_congr H,
    T.mf.measure_preimage (p.2.2.inter (T.mg.measurable p.1.2)).nullMeasurableSet]
theorem continuous_aeInverse {μ : Measure X} :
    @Continuous _ _ (weakTopology μ) (weakTopology μ) aeInverse := by
  letI := weakTopology μ
  apply continuous_induced_rng.2
  apply continuous_pi
  intro p
  simp_rw [Function.comp_apply, aeWeakRead_inv]
  have H : Continuous (fun (q : AeAut μ) (p : MeasEvent X × MeasEvent X) => aeWeakRead μ p q) :=
    continuous_induced_dom
  exact (continuous_apply p.swap).comp H
theorem continuous_asL1 {Z : Type*} [TopologicalSpace Z] (F : Z → AEPair intervalVol)
    (hF : @Continuous _ _ inferInstance (weakTopology intervalVol)
      (fun q => Quotient.mk (aeAutSetoid intervalVol) (F q))) :
    Continuous (fun q => (mkLaw (F q).f (F q).mf).1) := by
  have ht (z : Z) (A : Set UnitI) (hA : MeasurableSet A) :=
    (continuous_aeAut_iff_preimage F).1 hF z ⟨A,hA⟩
  have H := (continuous_compMeasurePreserving_of_preimage (fun q => (F q).f)
    (fun q => (F q).mf) ht).comp
    ((continuous_const : Continuous (fun _ : Z => intervalIdL1)).prodMk continuous_id)
  apply H.congr
  intro q
  apply Lp.ext
  have h₁ := Lp.coeFn_compMeasurePreserving intervalIdL1 (F q).mf
  have h₂ : (intervalIdL1 : UnitI → ℝ) =ᵐ[intervalVol] Subtype.val :=
    (mpIntervalAsL1 id measurable_id).coeFn_toLp
  have h₃ := (mpIntervalAsL1 (F q).f (F q).mf.measurable).coeFn_toLp
  filter_upwards [h₁, (F q).mf.quasiMeasurePreserving.ae h₂, h₃] with t h₁ h₂ h₃
  exact h₁.trans (h₂.trans h₃.symm)
#print axioms continuous_aeInverse
#print axioms continuous_asL1

theorem inversePair_inj : Injective
    (fun p : InversePairL1 => Quotient.mk (aeAutSetoid intervalVol) (inversePairToAE p)) := by
  intro p q h
  have H := Quotient.exact h
  change (inversePairToAE p).f =ᵐ[intervalVol] (inversePairToAE q).f ∧
    (inversePairToAE p).g =ᵐ[intervalVol] (inversePairToAE q).g at H
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    apply Lp.ext
    filter_upwards [clamp_ae p.1.1, H.1, clamp_ae q.1.1] with t h₁ h₂ h₃
    exact h₁.symm.trans ((congrArg Subtype.val h₂).trans h₃)
  · apply Subtype.ext
    apply Lp.ext
    filter_upwards [clamp_ae p.1.2, H.2, clamp_ae q.1.2] with t h₁ h₂ h₃
    exact h₁.symm.trans ((congrArg Subtype.val h₂).trans h₃)

def intervalEquiv : InversePairL1 ≃ AeAut intervalVol :=
  Equiv.ofBijective _ ⟨inversePair_inj, inversePair_surj⟩

theorem continuous_intervalEquiv_symm :
    @Continuous _ _ (weakTopology intervalVol) inferInstance intervalEquiv.symm := by
  letI := weakTopology intervalVol
  have hF : Continuous (fun q : AeAut intervalVol => Quotient.mk (aeAutSetoid intervalVol) q.out) := by
    simp only [Quotient.out_eq]
    exact continuous_id
  have hG : Continuous (fun q : AeAut intervalVol => Quotient.mk (aeAutSetoid intervalVol) q.out.inv) := by
    simp only [← aeInverse_mk, Quotient.out_eq]
    exact continuous_aeInverse
  have h₁ := continuous_asL1 (fun q : AeAut intervalVol => q.out) hF
  have h₂ := continuous_asL1 (fun q : AeAut intervalVol => q.out.inv) hG
  have HC : Continuous (fun q : AeAut intervalVol => (mkLaw q.out.f q.out.mf, mkLaw q.out.g q.out.mg)) :=
    (h₁.subtype_mk _).prodMk (h₂.subtype_mk _)
  apply Topology.IsInducing.subtypeVal.continuous_iff.2
  refine HC.congr ?_
  intro q
  have H := Quotient.exact (intervalEquiv.apply_symm_apply q |>.trans (Quotient.out_eq q).symm)
  let p := intervalEquiv.symm q
  change (inversePairToAE p).f =ᵐ[intervalVol] q.out.f ∧ (inversePairToAE p).g =ᵐ[intervalVol] q.out.g at H
  apply Prod.ext
  · apply Subtype.ext
    apply Lp.ext
    filter_upwards [(mpIntervalAsL1 q.out.f q.out.mf.measurable).coeFn_toLp, H.1, clamp_ae p.1.1]
      with t h₁ h₂ h₃
    exact h₁.trans ((congrArg Subtype.val h₂.symm).trans h₃)
  · apply Subtype.ext
    apply Lp.ext
    filter_upwards [(mpIntervalAsL1 q.out.g q.out.mg.measurable).coeFn_toLp, H.2, clamp_ae p.1.2]
      with t h₁ h₂ h₃
    exact h₁.trans ((congrArg Subtype.val h₂.symm).trans h₃)

def intervalHomeomorph : letI := weakTopology intervalVol; InversePairL1 ≃ₜ AeAut intervalVol := by
  letI := weakTopology intervalVol
  exact ⟨intervalEquiv, continuous_inversePairToAE, continuous_intervalEquiv_symm⟩

theorem interval_weak_polish : @PolishSpace (AeAut intervalVol) (weakTopology intervalVol) := by
  letI := weakTopology intervalVol
  exact intervalHomeomorph.symm.isClosedEmbedding.polishSpace
#print axioms interval_weak_polish
end A21Weak
