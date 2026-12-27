import IU885Descent

/-! Scoped endpoint for §8.8.5. This gives the full representation clause
and a continuous lift made of successive clopen tests with individual
mass bounds. It makes no claim of simultaneous conditional balancing,
domination by the coin measure, or equality of the pushed quotient laws. -/
namespace InvariantsUniversality.Internal884.Q885
open ZF InvariantsUniversality.Internal884.Bind Transfer
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
variable {Q W p ρ g L : M}

def BlockLift (Q p ρ g : M) :=
  ∃ F R G H, Successive g ρ F R ∧ MarginalBlocks ρ R F ∧
    MapOn G (power ωₘ) (power ωₘ) ∧ ContinuousBits G (power ωₘ) ∧
    (∀ x y, edge G x y → ReadBlocks R x y) ∧
    (∀ x y r s, edge G x r → edge G y s → EZero x y → EZero r s) ∧
    MapOn H Q Q ∧ LiftsOn p G H

theorem RepresentativeLaw.blocks (h : RepresentativeLaw Q p W ρ) (b : QuotientProjection Q p)
    (w : Nonprincipal Q W) (u : WordIndex L g) : BlockLift Q p ρ g := by
  obtain ⟨F,R,r⟩ := h.successive b w u
  obtain ⟨G,t,k,e,j⟩ := r.continuous_lift
  obtain ⟨H,l,a⟩ := b.descend t j
  exact ⟨F,R,G,H,r,r.marginals u h,t,k,e,j,l,a⟩

theorem internal_blocks_8_8_5 (M : Type u) [lang.Structure M] [ZF M] (ad : AD M) :
    ∃ D Q p μ L g : M, Degrees D ∧ Classes Q ∧ QuotientProjection Q p ∧
      IU845.Scope ωₘ (power ωₘ) μ ∅ₘ (IU851.Join.full (model M)) Q p ∧ WordIndex L g ∧
      (∀ B, IU845.Borel ωₘ (power ωₘ) B → FairNull ωₘ (fun r => r ∈ₘ B) → IU845.At μ B ∅ₘ) ∧
      (∀ F W, MapOn F D Q → Ultra Q W → Nonprincipal Q W → MartinImage F Q W →
        ∃ ρ, RepresentativeLaw Q p W ρ ∧ BlockLift Q p ρ g) ∧
      (∀ W ρ, Ultra Q W → RepresentativeLaw Q p W ρ →
        (∀ A v, InvariantEvent A → edge ρ A v → v = ∅ₘ ∨ v = IU851.Join.full (model M)) ∧
        ∀ V f, Ultra Q V → Nonprincipal Q V → PushOn Q W V f →
          ∃ σ, RepresentativeLaw Q p V σ ∧ BlockLift Q p σ g) := by
  obtain ⟨D,Q,p,μ,d,q,b,s,j,u⟩ := internal_representation_8_8_5 M ad
  obtain ⟨L,g,t⟩ := word_index M
  refine ⟨D,Q,p,μ,L,g,d,q,b,s,t,j,?_,?_⟩
  · intro F W f w a k
    obtain ⟨_,_,ρ,h⟩ := u F W f w k
    exact ⟨ρ,h,h.blocks b a t⟩
  intro W ρ w h
  refine ⟨fun _ _ => h.tail_trivial b,fun V f v a k => ?_⟩
  obtain ⟨_,σ,r⟩ := h.push s w v k
  exact ⟨σ,r,r.blocks b a t⟩
end InvariantsUniversality.Internal884.Q885
