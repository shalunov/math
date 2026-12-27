import IU13BWExtension
import IU13BGmSepGames

/-! Transport of actual maps and binary tapes along a transitive inclusion.
Only the source and target membership relations are used. -/
namespace IU13B.ModelBT.Wadge.Projective
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
variable {M E : ZFCModel.{0}} (e : Inclusion M E)
variable {A B f g n x y : M.obj}

theorem map_image (m : M.Map f A B) : E.Map (e.j f) (e.j A) (e.j B) := by
  have h : E.Rel (e.j A) (e.j B) (e.j f) (E.atPair (e.j f)) := by
    refine ⟨?_,fun _ _ _ _ => Iff.rfl⟩
    intro z hz
    obtain ⟨t,ht,rfl⟩ := (e.members _ _).mp hz
    obtain ⟨i,hi,rfl⟩ := m.1 _ ht
    exact ⟨_,_,(e.mem _ _).mpr hi,(e.mem _ _).mpr (m.2 _ hi).1,e.ordered _ _⟩
  refine (h.map ?_).1
  intro z hz
  obtain ⟨i,hi,rfl⟩ := (e.members _ _).mp hz
  refine ⟨_,(e.mem _ _).mpr (m.2 _ hi).1,(e.graph _ _ _).mpr (m.2 _ hi).2,?_⟩
  intro t ht p
  obtain ⟨y,_,rfl⟩ := (e.members _ _).mp ht
  exact congrArg e.j (map_at m ((e.graph _ _ _).mp p)).symm

theorem app_image (m : M.Map f A B) (hx : M.mem x A) :
    E.app (e.j f) (e.j x) = e.j (M.app f x) :=
  map_at (map_image e m) ((e.graph _ _ _).mpr (m.2 _ hx).2)

theorem omega_map_image (m : M.Map f M.omega M.omega) :
    E.Map (e.j f) E.omega E.omega := by
  rw [← e.natural]
  exact map_image e m

theorem real_image (h : real M x) : real E (e.j x) := by
  apply (E.laws.power_spec _ _).mpr
  rw [← e.natural]
  exact IU13B1.Large.sub_image e ((M.laws.power_spec _ _).mp h)

theorem same_image : same E (e.j n) (e.j x) (e.j y) ↔ same M n x y := by
  constructor
  · intro h i hi
    exact (e.mem _ _).symm.trans ((h _ ((e.mem _ _).mpr hi)).trans (e.mem _ _))
  · intro h z hz
    obtain ⟨i,hi,rfl⟩ := (e.members _ _).mp hz
    exact (e.mem _ _).trans ((h _ hi).trans (e.mem _ _).symm)

theorem extendsAt_image (m : M.Map f M.omega M.omega) (l : M.Map g M.omega M.omega)
    (hn : M.mem n M.omega) :
    extendsAt E (e.j n) (e.j f) (e.j g) ↔ extendsAt M n f g := by
  have p (i) (hi : M.mem i n) :
      E.app (e.j f) (e.j i) = E.app (e.j g) (e.j i) ↔ M.app f i = M.app g i := by
    have mi := M.omega_ord.1 _ hn _ hi
    rw [app_image e m mi,app_image e l mi]
    exact ⟨e.inj _ _,congrArg e.j⟩
  refine ⟨fun h i hi => (p _ hi).mp (h _ ((e.mem _ _).mpr hi)),?_⟩
  intro h z hz
  obtain ⟨i,hi,rfl⟩ := (e.members _ _).mp hz
  exact (p _ hi).mpr (h _ hi)

end IU13B.ModelBT.Wadge.Projective
