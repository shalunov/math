import IU13BNativeMSOrdinalFactors

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension IU13B.ModelBT.Wadge.Projective
variable {M E : ZFCModel.{0}}

theorem ordinal_factor_maps_are_preserved (e : Inclusion M E)
    {B B' α F F' T T' L L' p j : M.obj} {FE FE' LE LE' je : E.obj}
    (fm : ∀ f, M.mem f F ↔ M.Map f B α) (fm' : ∀ f, M.mem f F' ↔ M.Map f B' α)
    (rm : M.Map L F T) (ro : M.Onto L F T)
    (pm : M.Map p B' B) (jm : M.Map j T T')
    (exm : ∀ f, E.mem f FE ↔ E.Map f (e.j B) (e.j α))
    (exm' : ∀ f, E.mem f FE' ↔ E.Map f (e.j B') (e.j α))
    (low : ∀ f, M.mem f F → E.app LE (e.j f) = e.j (M.app L f))
    (high : ∀ f, M.mem f F' → E.app LE' (e.j f) = e.j (M.app L' f))
    (fac : ∀ f f', M.mem f F → M.mem f' F' → PullFunction M B' p f f' →
      M.app j (M.app L f) = M.app L' f')
    (efac : ∀ f f', E.mem f FE → E.mem f' FE' → PullFunction E (e.j B') (e.j p) f f' →
      E.app je (E.app LE f) = E.app LE' f') :
    ∀ x, E.mem x (e.j T) → E.app je x = E.app (e.j j) x := by
  intro x hx
  obtain ⟨z,zt,rfl⟩ := (e.members _ _).mp hx
  obtain ⟨f,fF,rfl⟩ := ro _ zt
  have fM := (fm _).mp fF
  obtain ⟨f',f'M,read⟩ := internal_map_compose pm fM
  have f'F := (fm' _).mpr f'M
  have pull := (def_pull_function_iff pm fM f'M).mpr read
  have proof : PullFunction E (e.j B') (e.j p) (e.j f) (e.j f') := by
    apply (def_pull_function_iff (map_image e pm) (map_image e fM) (map_image e f'M)).mpr
    intro x xb
    obtain ⟨a,ab,rfl⟩ := (e.members _ _).mp xb
    rw [checked_map_value e f'M ab,checked_map_value e pm ab,checked_map_value e fM (pm.2 _ ab).1,
      read _ ab]
  have a := efac _ _ ((exm _).mpr (map_image e fM)) ((exm' _).mpr (map_image e f'M)) proof
  rw [low _ fF,high _ f'F] at a
  rw [checked_map_value e jm (rm.2 _ fF).1,fac _ _ fF f'F pull]
  exact a

end IU13B1.Large
