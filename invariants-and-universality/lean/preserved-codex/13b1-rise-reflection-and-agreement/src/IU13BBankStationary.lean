import IU13BBankClub

namespace IU13B1.Bank
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
variable {M E : ZFCModel.{0}} (e : Inclusion M E) {o X U V A B D H R T Y W P J S Z F K L : M.obj}
  {a b c d f g h i j k l m n r s t u v w x y z : M.obj}
set_option maxHeartbeats 3500000


/-- A stationary set in the larger world whose points pull back to
cofinality-one points of the specified original club. -/
theorem stationary (one : e.j M.omegaOne = E.omegaOne) (two : e.j M.omegaTwo = E.omegaTwo)
    (p : Club M B) : ∃ S, Stationary E S ∧
      ∀ z, E.mem z S → ∃ a, M.mem a B ∧ M.Cofinality M.omegaOne a ∧ e.j a = z := by
  have l := club e two p
  obtain ⟨R,r⟩ := E.relate E.omegaTwo E.omegaTwo (E.env (e.j B))
    (fun s => E.mem (s 1) (s 2) ∧ E.mem (s 0) (s 1)) (by int16410)
  change E.Rel _ _ R (fun x y => E.mem y (e.j B) ∧ E.mem x y) at r
  obtain ⟨f,m,k⟩ := select r (fun i u => by
    obtain ⟨j,v,t⟩ := l.unb _ u
    exact ⟨j,l.sub _ v,v,t⟩)
  obtain ⟨S,s,w⟩ := cuts m
  refine ⟨S,s,?_⟩
  intro z h
  obtain ⟨z₀,d,c⟩ := (w _).mp h
  obtain ⟨_,t,_⟩ := c.2.1
  have b : E.mem z (e.j B) := by
    refine l.closed _ z₀ ⟨⟨_,(t.2 _ E.laws.omegaOne_spec.2.1).1⟩,?_⟩
    intro i u
    have v := E.laws.omegaTwo_spec.1.1.1 _ z₀ _ u
    exact ⟨_,(k _ v).1,d _ _ u (m.2 _ v).2,(k _ v).2⟩
  obtain ⟨a,g,rfl⟩ := (e.members _ _).mp b
  exact ⟨_,g,below e one (p.sub _ g) c,rfl⟩

end IU13B1.Bank
