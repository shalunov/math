import IU13BNativeMSOrdinalUltrapower

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
open IU13B.ModelBT.Wadge.Projective
variable {M E : ZFCModel.{0}}

theorem checked_map_value (e : Inclusion M E) {B α f x : M.obj}
    (fm : M.Map f B α) (hx : M.mem x B) :
    E.app (e.j f) (e.j x) = e.j (M.app f x) :=
  map_at (map_image e fm) ((e.graph _ _ _).mpr (fm.2 _ hx).2)

theorem support_lift_comparison (e : Inclusion M E) {B U α f g : M.obj} {ν : E.obj}
    (scope : ∀ D, M.mem D U → M.sub D B)
    (hν : ∀ D, E.mem D ν ↔ E.sub D (e.j B) ∧ ∃ Y, M.mem Y U ∧ E.sub (e.j Y) D)
    (fm : M.Map f B α) (gm : M.Map g B α)
    {R : M.obj → M.obj → Prop} {S : E.obj → E.obj → Prop}
    (cmp : ∀ x y, R x y ↔ S (e.j x) (e.j y)) :
    LargePred M U (fun a => R (M.app f a) (M.app g a)) ↔
      LargePred E ν (fun a => S (E.app (e.j f) a) (E.app (e.j g) a)) := by
  constructor
  · rintro ⟨D,d,p⟩
    have sub : E.sub (e.j D) (e.j B) := by
      intro a aD
      obtain ⟨x,xD,rfl⟩ := (e.members _ _).mp aD
      exact (e.mem _ _).mpr (scope _ d _ xD)
    refine ⟨e.j D,(hν _).mpr ⟨sub,D,d,fun _ h => h⟩,fun a aD => ?_⟩
    obtain ⟨x,xD,rfl⟩ := (e.members _ _).mp aD
    have xb := scope _ d _ xD
    rw [checked_map_value e fm xb,checked_map_value e gm xb]
    exact (cmp _ _).mp (p _ xD)
  · rintro ⟨D,d,p⟩
    obtain ⟨_,Y,y,s⟩ := (hν _).mp d
    refine ⟨Y,y,fun a aY => (cmp _ _).mpr ?_⟩
    have ab := scope _ y _ aY
    rw [←checked_map_value e fm ab,←checked_map_value e gm ab]
    exact p _ (s _ ((e.mem _ _).mpr aY))

end IU13B1.Large
