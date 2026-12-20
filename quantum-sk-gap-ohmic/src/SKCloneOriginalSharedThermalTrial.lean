module
public import SKCloneOriginalActualSampledFiber
public import SKRSpinLaw

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro WardSpectral
open scoped ENNReal NNReal Classical BigOperators
namespace SK

variable {Γ β : ℝ} {hΓ : 0≤Γ} {hβ : 0<β}
variable {ν : ProbabilityMeasure CloneRetained}

def cloneSharedThermalTrial (Γ : ℝ) (hβ : 0<β) (ν : ProbabilityMeasure CloneRetained)
    (x : CloneRetained) (j : ℕ) (τ : ProbabilityMeasure ℝ) : Prop :=
  ∀ (d : ℕ),2≤d→∀ (m : ℕ) (word : Fin m→Fin d) (b : Bool),
    Tendsto (fun n=>hitAverage hβ ν j word b n x) atTop
      (𝓝 (∫ y,∏ i : Fin d, (∫ p,(timeMean β (0:Fin 1) p)^
        (Finset.univ.filter (fun a=>word a=i)).card
        ∂thermalTilt Γ hβ (x.1 (j,j)) (cloneActualDualRadius hβ x j) y) ∂τ.toMeasure))

private theorem clone_per_copy_power {d m : ℕ} (β : ℝ) (word : Fin m→Fin d) (i : Fin d)
    (p : History 1) :
    cloneOriginalPerCopyWord β word i p =
    (timeMean β (0:Fin 1) p)^((Finset.univ.filter (fun a=>word a=i)).card) := by
  simp only [cloneOriginalPerCopyWord,Finset.prod_const]

/-- Every finite vector of nonnegative integer powers, including its
zeros, is encoded by one word of exactly the required finite arity. -/
theorem clone_multiplicity_word {d : ℕ} (P : Fin d→ℕ) :
    ∃ (m : ℕ) (word : Fin m→Fin d),∀ i,(Finset.univ.filter (fun a=>word a=i)).card=P i := by
  let A := (i : Fin d) × Fin (P i)
  let e := Fintype.equivFin A
  let word := fun a=>(e.symm a).1
  refine ⟨Fintype.card A,word,fun i=>?_⟩
  let E : Fin (P i) ↪ Fin (Fintype.card A) :=
    ⟨fun f=>e ⟨i,f⟩,fun a b h=>eq_of_heq (Sigma.mk.inj_iff.mp (e.injective h)).2⟩
  have he : Finset.map E Finset.univ = Finset.univ.filter (fun a=>word a=i) := by
    ext a
    simp only [Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨f,rfl⟩
      change (e.symm (e ⟨i,f⟩)).1=i
      rw [e.symm_apply_apply]
    · intro ha
      change (e.symm a).1=i at ha
      rcases h : e.symm a with ⟨j,f⟩
      have hj : j=i := (congrArg Sigma.fst h).symm.trans ha
      subst j
      exact ⟨f,by change e ⟨i,f⟩=a; rw [← h,e.apply_symm_apply]⟩
  rw [← he,Finset.card_map,Finset.card_univ,Fintype.card_fin]

/-- The incoming thermal branch must name the same literal hitAverage,
not an unrelated array with the same scalar marginal. All powers
therefore agree by uniqueness of the limit, on that actual sample. -/
theorem clone_same_original_hits_mixed_powers
    {x : CloneRetained} {j : ℕ} {τ σ : ProbabilityMeasure ℝ}
    {L : Kernel ℝ (History 1)}
    (hPhysical : ∀ (d : ℕ),0<d→∀ (m : ℕ) (word : Fin m→Fin d) (b : Bool),
        Tendsto (fun n=>hitAverage hβ ν j word b n x) atTop
          (𝓝 (∫ y,∏ i : Fin d,(∫ p,cloneOriginalPerCopyWord β word i p ∂L y) ∂σ.toMeasure)))
    (hThermal : cloneSharedThermalTrial Γ hβ ν x j τ) :
    ∀ (d : ℕ),2≤d→∀ P : Fin d→ℕ,
      (∫ y,∏ i : Fin d,(∫ p,(timeMean β (0:Fin 1) p)^(P i) ∂L y) ∂σ.toMeasure) =
        ∫ y,∏ i : Fin d,(∫ p,(timeMean β (0:Fin 1) p)^(P i)
          ∂thermalTilt Γ hβ (x.1 (j,j)) (cloneActualDualRadius hβ x j) y) ∂τ.toMeasure := by
  intro d hd P
  obtain ⟨m,word,hWord⟩ := clone_multiplicity_word P
  have hp := hPhysical d (by omega) m word false
  have ht := hThermal d hd m word false
  simp only [clone_per_copy_power,hWord] at hp ht
  exact tendsto_nhds_unique hp ht

end SK
end
end
#print axioms SK.clone_multiplicity_word
#print axioms SK.clone_same_original_hits_mixed_powers
