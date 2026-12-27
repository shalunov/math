import S8111Finite

/-! Finite Zero phase switch for one fixed, actual strategy announcement. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Challenge
universe u
variable {M : Model.{u}} {T : Tree M} {k : N M}
variable {P s A z a Q w f : M.obj} {c : ClosedPayoff T P}
set_option maxHeartbeats 3500000
set_option maxRecDepth 4900

/-- The shared announcement fixes Q. One absolute True table, one descending
selector and one total legal move graph serve all finite traces through f. -/
theorem finite_phase_switch (ac : Brief824.Relative.choice M.toSets)
    (v : Strategy (arena c k) True s) (o : Fixed.Shared c k s A z a Q w f) :
    ∃ B F X G t L J H, Positive.Region T P Q B F X G ∧
      J = Phase.graph T P k s Q w f X t L ∧ H = Phase.traces T f J ∧
      Strategy T True J ∧ Phase.FiniteSwitch c k s A z a Q w f B F X G t L J H := by
  obtain ⟨B,F,X,G,t,d⟩ := Phase.prepare ac v o
  obtain ⟨L,p⟩ := d.build ac
  exact ⟨B,F,X,G,t,L,_,_,d.region,rfl,rfl,p.legal,p.finite⟩

/-- Read the offer once at the given ask prefix. The local selector is allowed
to depend on this prefix. No compatibility between different offers is asserted. -/
theorem fixed_phase_client (c : ClosedPayoff T P) (ac : Brief824.Relative.choice M.toSets)
    (v : Strategy (arena c k) True s) (u : M.mem A T.nodes) (l : reply k ≤ depth T A) :
    ∃ z a Q w f B F X G t L J H, Fixed.Shared c k s A z a Q w f ∧
      read M s z = M.ordered a Q ∧ Positive.Region T P Q B F X G ∧ Strategy T True J ∧
      Phase.FiniteSwitch c k s A z a Q w f B F X G t L J H := by
  obtain ⟨z,a,Q,w,f,o⟩ := Fixed.read_prefix (closed_challenge T P k c ac) v u l
  obtain ⟨B,F,X,G,t,L,J,H,r,_,_,p,b⟩ := finite_phase_switch ac v o
  exact ⟨z,a,Q,w,f,B,F,X,G,t,L,J,H,o,o.readback.chosen,r,p,b⟩

end IU8111DC.TreeGame.Challenge
