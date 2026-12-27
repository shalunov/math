import NamedFaces

/-!
# §17.9.6, checked implications

The forcing output and the internal mathematical implication are separate.
In particular, a Boolean name for a bijection does not give a bijection of
ground sets. No theorem here converts a Lean proof about types into a proof
in the language of ZFC, or asserts consistency of a model of that theory.
-/

namespace FixedCardinal
open Cardinal ClarksonHost IU1794
universe u

/-- The actual GCH and Cohen calculation for this cardinal. The first
presentation uses finite partial functions, the second uses the cube.
Both give the same types of obstruction for *named* decoder graphs. -/
theorem ground_and_forcing (h : GCH.{u}) :
    Positive fixedK.{u} ∧
    Power.Exact (CohenAlgebra fixedK.{u}) ℵ₀ fixedK ∧
    Power.Exact (CohenAlgebra fixedK.{u}) fixedK (2 ^ fixedK) ∧
    AllFaces (CohenAlgebra fixedK.{u}) fixedK fixedTheta ∧
    WTaggedOmission (CohenAlgebra fixedK.{u}) fixedK fixedTheta ∧
    CohenAt fixedK.{u} fixedTheta ∧
    IU1631.Result (Cohen.Algebra fixedK.{u}) fixedK ∧
    Power.Exact (Cohen.Algebra fixedK.{u}) ℵ₀ fixedK ∧
    AllFaces (Cohen.Algebra fixedK.{u}) fixedK fixedTheta ∧
    WTaggedOmission (Cohen.Algebra fixedK.{u}) fixedK fixedTheta := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := finite_condition_faces h
  obtain ⟨t,c,a⟩ := cube_faces h
  exact ⟨ground h,h₁,h₂,h₃,h₄,fixed_cohen h,t,c,a,named_omission a⟩

/-- All ordinary host implications. The second implication explicitly
uses the *internal* facts of §17.9.4. It instantiates §17.9.5 on
arbitrary families of real hosts in that same mathematical universe. -/
theorem ordinary_shkarin :
    (GCH.{u} → Positive fixedK.{u}) ∧
    (fixedK.{u} = 𝔠 → IU179.FaceNumbers fixedK.{u} fixedTheta →
      Negative fixedK.{u} ∧ ExactLists fixedK.{u}) ∧
    ∀ κ : Cardinal.{u}, ℵ₀ ≤ κ →
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : NormedSpace ℝ H),
      CompleteSpace H ∧ (∃ S : Set H, Dense S ∧ #↥S ≤ κ) ∧ RealClarkson 2 H ∧
      ∀ (G : Type u) [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G],
        (∃ S : Set G, Dense S ∧ #↥S ≤ κ) → RealClarkson 2 G → Nonempty (G →ₗᵢ[ℝ] H) :=
  ⟨ground,negative_from_faces,fun _ hk => hilbert_host hk⟩

/-- A weaker input requirement using only omissions of tagged
face decoders, with any presentation of the output alphabet. -/
theorem from_internal_tables (hc : fixedK.{u} = 𝔠)
    (h : IU179.TaggedOmission fixedK.{u} fixedTheta (IU1631.Color fixedK)) :
    Negative fixedK.{u} ∧ ExactLists fixedK.{u} :=
  negative_from_tagged hc (mk_ord_toType _) h

end FixedCardinal
