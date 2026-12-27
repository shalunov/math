import IU13BProjMiss
import IU13BWordUpMaps
namespace IU13B.ModelBT.Wadge.Projective
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
variable {M E : ZFCModel.{0}} (e : Inclusion M E)
  {F d k r x y a b n s t p q z u v i j W : M.obj}

theorem fits_image :
    PrefixFits E (e.j n) (e.j s) (e.j t) (e.j p) (e.j q)
      (e.j x) (e.j y) (e.j a) (e.j b) ↔ PrefixFits M n s t p q x y a b := by
  have sub (x y) : E.sub (e.j x) (e.j y) ↔ M.sub x y :=
    ⟨fun h i u => (e.mem _ _).mp (h _ ((e.mem i x).mpr u)),sub_image e⟩
  unfold PrefixFits
  rw [sub,sub,same_image,same_image]

theorem inj_image (m : M.Map d F v) (inj : M.InjOn d F) :
    E.InjOn (e.j d) (e.j F) := by
  intro a b ha hb eq
  obtain ⟨i,hi,rfl⟩ := (e.members _ _).mp ha
  obtain ⟨j,hj,rfl⟩ := (e.members _ _).mp hb
  rw [app_image e m hi,app_image e m hj] at eq
  exact congrArg e.j (inj i j hi hj (e.inj _ _ eq))

theorem packet_image (h : Packet M M.omega n s t p q z) :
    Packet E E.omega (e.j n) (e.j s) (e.j t) (e.j p) (e.j q) (e.j z) := by
  rw [←e.natural]
  refine ⟨(e.mem _ _).mpr h.1,sub_image e h.2.1,sub_image e h.2.2.1,
    map_image e h.2.2.2.1,map_image e h.2.2.2.2.1,_,_,_,rfl,rfl,rfl,?_⟩
  rw [packet_eq h,e.ordered,e.ordered,e.ordered,e.ordered]

end IU13B.ModelBT.Wadge.Projective
