import IU885Cover
import IU845ZeroOne

/-! The representation clause of Theorem 8.8.5 on the original model.
The indicator is literally the one produced in IU885ReceiverBorel. -/
namespace InvariantsUniversality.Internal884.Q885
open ZF InvariantsUniversality.Internal884.Bind Transfer
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
variable {Q W p μ : M}

theorem BorelSections.to_coin (h : BorelSections Q W)
    (z : ∀ B, IU845.Borel ωₘ (power ωₘ) B → FairNull ωₘ (fun r => r ∈ₘ B) → IU845.At μ B ∅ₘ) :
    IU845.Commutes ωₘ (power ωₘ) μ ∅ₘ Q W := by
  intro A a
  obtain ⟨G,g,r⟩ := h A a
  refine ⟨G,g,fun y k => ?_⟩
  obtain ⟨B,b,j,t⟩ := r y k
  exact ⟨B,b,z _ b j,t⟩

def RepresentativeLaw (Q p W ρ : M) :=
  IU845.Represents ωₘ (power ωₘ) Q p ρ (IU851.Join.recode (model M) (IU851.kappa (model M) Q W)) ∧
  IU845.At ρ (power ωₘ) (IU851.Join.full (model M)) ∧
  IU845.CountablyAdditive ωₘ (power ωₘ) ∅ₘ ρ

theorem represent_commuting (s : IU845.Scope ωₘ (power ωₘ) μ ∅ₘ (IU851.Join.full (model M)) Q p)
    (u : IU845.UF Q W) (h : IU845.Commutes ωₘ (power ωₘ) μ ∅ₘ Q W) :
    ∃ ρ, RepresentativeLaw Q p W ρ := by
  have Z := IU851.Join.host (model M)
  obtain ⟨_,τ,t,_,j,_⟩ := IU845.printed_internal_zero_one_8_4_5 M Z _ _ _ _ _ _ _ _ s u
  obtain rfl := IU851.Join.indicator_unique (M:=model M) t
  obtain ⟨ρ,r,b⟩ := j.mpr h
  exact ⟨ρ,r,b,r.1.countable Z s⟩

/-- One common coin, the actual projection, and a countably additive
probability on the representatives for every internal Martin image. -/
theorem internal_representation_8_8_5 (M : Type u) [lang.Structure M] [ZF M] (ad : AD M) :
    ∃ D Q p μ : M, Degrees D ∧ Classes Q ∧ QuotientProjection Q p ∧
      IU845.Scope ωₘ (power ωₘ) μ ∅ₘ (IU851.Join.full (model M)) Q p ∧
      (∀ B, IU845.Borel ωₘ (power ωₘ) B → FairNull ωₘ (fun r => r ∈ₘ B) → IU845.At μ B ∅ₘ) ∧
      ∀ F W, MapOn F D Q → Ultra Q W → MartinImage F Q W →
        IU845.Complete ωₘ Q W ∧ IU845.Commutes ωₘ (power ωₘ) μ ∅ₘ Q W ∧
          ∃ ρ, RepresentativeLaw Q p W ρ := by
  obtain ⟨μ,g,z⟩ := fair_graph_zero M ad
  obtain ⟨_,w,a,b,e,o,D,Q,p,d,q,r,t,h⟩ := internal_borel_commutation_8_8_5 M ad
  have s : IU845.Scope ωₘ (power ωₘ) μ ∅ₘ (IU851.Join.full (model M)) Q p :=
    ⟨w,a,b,e,o,g,t⟩
  refine ⟨D,Q,p,μ,d,q,r,s,z,fun F W m u i => ?_⟩
  obtain ⟨_,_,_,k⟩ := h F m
  obtain ⟨j,l,_,_,_,v⟩ := k W u i
  have c := v.to_coin z
  exact ⟨l,c,represent_commuting s j c⟩
end InvariantsUniversality.Internal884.Q885
