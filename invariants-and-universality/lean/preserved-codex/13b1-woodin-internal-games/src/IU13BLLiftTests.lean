import IU13BLJoint
import IU13BLWoodin
import IU13BAgCover

/-! Testing the join in a small extension. The very same model with
both cardinals still has the specific two comparison games. -/
namespace IU13B1.SmallNames
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection
open IU13B1.Large IU11121.Forcing IU11121.Extension
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  (A : Presentation P) {G : Set M.obj} (g : Generic P G)
  {δ θ V H κ l b f L R D N B j : M.obj}

open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank

theorem extension_games {k : M.obj} (h : Woodin M δ) (lt : M.mem δ k)
    (hk : IU13B1.Large.Measurable M k) (s : Small M δ A.carrier) :
    let E := extension A g
    Woodin E (check A g δ) ∧ E.mem (check A g δ) (check A g k) ∧
    IU13B1.Large.Measurable E (check A g k) ∧
    ∃ T C P F d W I, (∀ U, E.mem U T ↔ CantorOpen E U) ∧ Generated E (E.power E.omega) T C ∧
      E.Product (E.power E.omega) (E.power E.omega) P ∧ words E F ∧
      E.Map d F E.omega ∧ E.InjOn d F ∧ E.Onto d F E.omega ∧
      WF E F d W ∧ complement E (E.power E.omega) W I ∧
      ∀ L : Line E, L.Valid → SequenceCover E T → ¬Conclusion E → Undecided E T C P W I := by
  intro E
  obtain ⟨a,b,c⟩ := small_extension_full A g h lt hk s
  obtain ⟨T,C,ct,r⟩ := cantor_events E
  obtain ⟨Q,q⟩ := E.cartesian (E.power E.omega) (E.power E.omega)
  obtain ⟨F,d,W,I,w,m,i,o,v,u,_⟩ := square_games q ct
  exact ⟨a,b,c,T,C,Q,F,d,W,I,ct,r,q,w,m,i,o,v,u,fun _ l seq =>
    joint_obstruction w m i v u ct r q seq.piece l⟩

end IU13B1.SmallNames
