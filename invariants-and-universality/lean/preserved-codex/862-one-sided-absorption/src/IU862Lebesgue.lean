import IU862CompactBound
import IU862FairOrbit

open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Bridge
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3200000
set_option maxRecDepth 5200

/-- The translated fair degree law decides every internal test. -/
theorem translated_fair_ultra {μ : M.obj} (ad : AD M) (p : NativeFair M μ) (a : Real M) :
    Ultra M (Deg M) (shiftedLaw a μ) := by
  apply shifted_ultra_of_decision a p.1
  intro A s
  obtain ⟨E,e⟩ := sep (C M) ((V.degree ((RV.const a).join (RV.view (V.root M)))).mem (V.const A))
  have test (x : Real M) : M.mem x.v E ↔ M.mem (degree (join a x)) A := by
    rw [e,view_eq,and_iff_right ((C_spec _).mpr ⟨x,rfl⟩)]
  obtain ⟨K,k,c,r,t⟩ := closed_alternative ad p.1 E
  rcases t with t|t
  · exact .inl (fair_closed_shifted p a s k c r (fun x hx => (test x).mp (t x.v hx)))
  · refine .inr (fair_closed_shifted p a (fun _ h => ((diff_spec _ _ _).mp h).1) k c r ?_)
    intro x hx
    exact (diff_spec _ _ _).mpr ⟨(deg_spec _).mpr ⟨_,rfl⟩,fun ha =>
      ((clopenDiff_spec _ _ _).mp (t x.v hx)).2 ((test x).mpr ha)⟩

/-- The last displayed equivalences for a parameter degree. The fair probability,
translated degree law, ordered tensor and full independent power all exist
inside this model. All genuine choices of a tensor and power give the same tests. -/
theorem translated_equivalences {L : M.obj} (ad : AD M)
    (l : Ultra M (Deg M) L) (m : Martin M L) :
    ∃ μ, NativeFair M μ ∧ (∀ ρ, NativeFair M ρ → ρ = μ) ∧
      Maps M (Deg M) (M.power (M.power (Deg M))) (shiftFamily M μ) ∧
      ∀ d, M.mem d (Deg M) → let W := read M (shiftFamily M μ) d
        (∀ a : Real M, degree a = d → W = shiftedLaw a μ) ∧
        Ultra M (Deg M) W ∧
        (∃ T, TensorLaw M (Deg M) (Deg M) W L T) ∧
        (∃ ν, BorelProbability M ν ∧ RowRepresentsDegreeLaw M ν W) ∧
        ∀ T ν, TensorLaw M (Deg M) (Deg M) W L T → BorelProbability M ν →
          RowRepresentsDegreeLaw M ν W →
          Ultra M (Arrays M M.omega) (powerLaw M ν) ∧
          (Projects M (Deg M) L (Deg M) W ↔
            Projects M (ProdObj M (Deg M) (Deg M)) T (Deg M) L ∧
            Projects M (Deg M) L (ProdObj M (Deg M) (Deg M)) T) ∧
          ((Projects M (ProdObj M (Deg M) (Deg M)) T (Deg M) L ∧
            Projects M (Deg M) L (ProdObj M (Deg M) (Deg M)) T) ↔
            Projects M (Deg M) L (Arrays M M.omega) (powerLaw M ν)) := by
  obtain ⟨μ,p⟩ := native_fair_exists ad
  refine ⟨μ,p,fun _ q => native_fair_unique q p,shiftFamily_maps μ,fun d hd => ?_⟩
  obtain ⟨a,rfl⟩ := (deg_spec _).mp hd
  dsimp only
  rw [shiftFamily_read]
  have w := translated_fair_ultra ad p a
  exact ⟨fun _ e => shiftedLaw_congr e.symm p p,w,tensor_exists w l,
    shifted_representation p.1 (shiftedLaw_degree a μ),
    fun _ _ t b r => represented_power_chain ad l m w t b r⟩

end IU862.Native.Bridge
end
