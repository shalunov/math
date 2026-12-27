import P8111Branch

/-! Zero's finite positive branch. The table is fixed before testing the safety of any reply. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Challenge
open Positive
universe u
variable {M : Model.{u}} {T : Tree M} {k : N M}
variable {P B₀ F₀ X₀ G₀ W a Q h s t w z f : M.obj} {c : ClosedPayoff T P}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4900

/-- On the announced Q itself, the absolute reacher is True. Safety of the reply
stem suffices for the certificate. Safety through h gives the finite lift of h. -/
theorem positive_finite_lift (o : Fixed.FixedOffer c k s h z a Q w f B₀ F₀ X₀ G₀ t W)
    (matched : Fixed.Matched k h a) (u : M.mem h Q) (l : finish k ≤ depth T h) :
    ∃ B F X G, Region T P Q B F X G ∧
      (let b := cut h (finish k)
       let R := defense T k Q b X
       let J := lifts T k w b R
       (Clear T k X b → Positive.Branch c k s h z a Q w f B F X G b R J) ∧
       (Clear T k X h → Success T P Q b R ∧ Family c k s z a Q w f b X R J ∧
        M.mem h (domain T b R) ∧ Lifted c k s z a Q w f b R h (read M J h) ∧
        M.mem (cut (read M J h) (finish k)) (positive T P k) ∧
        read M (projectionGraph T P k) (read M J h) = h ∧
        depth (arena c k) (read M J h) = depth T h)) := by
  obtain ⟨B,F,X,G,r⟩ := region o.shared.readback.second.1 P
  refine ⟨B,F,X,G,r,branch_at o.shared r u l matched,?_⟩
  intro safe
  obtain ⟨d,v,y⟩ := safe_lift o.shared r u l matched safe
  exact ⟨d.cert,d.family,v,y,y.mark,y.projects,y.length⟩

/-- One actual announcement and one absolute True region serve all agreeing
histories, including different legal replies. No condition on the old guard is used. -/
theorem fixed_positive_client (c : ClosedPayoff T P) (ac : Brief824.Relative.choice M.toSets)
    (v : Strategy (arena c k) True s) (u : M.mem h T.nodes) (l : reply k ≤ depth T h) :
    ∃ z a Q w f B₀ F₀ X₀ G₀ t W B F X G, Fixed.FixedOffer c k s h z a Q w f B₀ F₀ X₀ G₀ t W ∧
      Region T P Q B F X G ∧
      (∀ g, M.mem g Q → finish k ≤ depth T g → Agrees h g (ask k) → Fixed.Matched k g a →
        let b := cut g (finish k)
        let R := defense T k Q b X
        let J := lifts T k w b R
        (Clear T k X b → Positive.Branch c k s g z a Q w f B F X G b R J) ∧
        (Clear T k X g → M.mem g (domain T b R) ∧ Lifted c k s z a Q w f b R g (read M J g))) := by
  obtain ⟨z,a,Q,w,f,B₀,F₀,X₀,G₀,t,W,o,_⟩ := fixed_announcement c ac v u l
  obtain ⟨B,F,X,G,r⟩ := region o.shared.readback.second.1 P
  refine ⟨z,a,Q,w,f,B₀,F₀,X₀,G₀,t,W,B,F,X,G,o,r,?_⟩
  intro g q j e m
  have d := o.shared.agree (r.tree.sub _ q) (ll (le_of_lt (later k)) j) e
  exact ⟨branch_at d r q j m,fun y => (safe_lift d r q j m y).2⟩

end IU8111DC.TreeGame.Challenge
