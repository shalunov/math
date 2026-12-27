import I8111Transfer
import YuFixedInstance
import YuExactClient

/-! §8.11.4, inv:t:yu. Borel tests for relative randomness. -/

open IU16410 IU823FO IU821FO IU8111

namespace IU8114.Transport
universe u

/-- Decide the fixed game for the very family of degrees of the outputs of f. -/
theorem B_implies_Y {M : IU823FO.Model.{u}} (dc : IU8111.DC M) (b : BTest M) : Yu M := by
  obtain ⟨f, realMap, invariant, coneLaw⟩ := b
  obtain ⟨F, W, e⟩ := fixed_instance dc realMap invariant coneLaw
  have decision : IU8111.Decided M F (S 1) (ev 1) :=
    IU8111.decide_borel_sections M dc F e.incidence e.sections (S 1) (ev 1)
  exact fixed_client dc realMap invariant coneLaw e.family decision

/-- The three existence statements of §8.11.4 are pairwise equivalent in M. -/
theorem inv_t_yu (M : IU823FO.Model.{u}) (dc : IU8111.DC M) :
    (BTest M ↔ Yu M) ∧ (Yu M ↔ Uniform M) ∧ (BTest M ↔ Uniform M) := by
  have byu : BTest M ↔ Yu M := ⟨B_implies_Y dc, Y_implies_B dc⟩
  have yu : Yu M ↔ Uniform M := ⟨Y_implies_U dc, U_implies_Y dc⟩
  exact ⟨byu, yu, byu.trans yu⟩

end IU8114.Transport
