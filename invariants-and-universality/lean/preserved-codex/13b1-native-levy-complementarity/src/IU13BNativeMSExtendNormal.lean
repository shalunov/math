import IU13BNativeMSGroundRepresentative

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  (A : Presentation P) {G : Set M.obj} (g : Generic P G)
variable {k U : M.obj}

theorem small_extension_normal_measure (hU : Ultra M k U) (norm : NormalMeasure M k U)
    (hk : M.Ordinal k) (w : M.mem M.omega k) (small : Small M k A.carrier) :
    ∃ ν, Ultra (extension A g) (check A g k) ν ∧
      NormalMeasure (extension A g) (check A g k) ν ∧
      ∀ X, (extension A g).mem X ν ↔
        (extension A g).sub X (check A g k) ∧
        ∃ Y, M.mem Y U ∧ (extension A g).sub (check A g Y) X := by
  let E := extension A g
  let e : Inclusion M E := ⟨check A g,fun _ _ p => check_injective A g p,old_members A g⟩
  have ew : E.mem E.omega (check A g k) := by
    change E.mem E.omega (e.j k)
    rw [←e.natural]
    exact (e.mem _ _).mpr w
  obtain ⟨ν,v,p⟩ := generate (base_image e hU.toBase)
    (checked_homogeneous A g hk w hU small) ew
  have new_members X : E.mem X ν ↔
      E.sub X (check A g k) ∧ ∃ Y, M.mem Y U ∧ E.sub (check A g Y) X := by
    refine (p _).trans (and_congr_right fun _ => ?_)
    exact ⟨fun ⟨Y,hy,hsub⟩ => by
      obtain ⟨Z,hZ,rfl⟩ := (e.members _ _).mp hy
      exact ⟨Z,hZ,hsub⟩,fun ⟨Y,hy,sub⟩ => ⟨e.j Y,(e.mem _ _).mpr hy,sub⟩⟩
  refine ⟨ν,v,?_,new_members⟩
  intro f fm reg
  obtain ⟨D,dν,d⟩ := reg
  obtain ⟨_,Y,hY,yd⟩ := (new_members _).mp dν
  obtain ⟨F,Z,fm',hZ,read⟩ := small_extension_ground_ordinal_function A g hU small f fm
  obtain ⟨T,hT,ty,tz⟩ := hU.inter _ _ hY hZ
  have oldreg : LargePred M U (fun x => M.mem (M.app F x) x) := by
    refine ⟨T,hT,fun x tx => (e.mem _ _).mp ?_⟩
    have xc : E.mem (e.j x) (e.j Y) := (e.mem _ _).mpr (ty _ tx)
    have m := d _ (yd _ xc)
    change E.mem (E.app f (e.j x)) (e.j x) at m
    have r : E.app f (e.j x) = e.j (M.app F x) := read _ (tz _ tx)
    rw [r] at m
    exact m
  obtain ⟨c,ck,C,hC,constant⟩ := norm _ fm' oldreg
  obtain ⟨B,hB,bc,bz⟩ := hU.inter _ _ hC hZ
  have bk : E.sub (e.j B) (e.j k) := by
    intro x xb
    obtain ⟨a,ab,rfl⟩ := (e.members _ _).mp xb
    exact (e.mem _ _).mpr (hU.sets _ hB _ ab)
  have bν := (new_members (e.j B)).mpr ⟨bk,B,hB,fun _ h => h⟩
  refine ⟨e.j c,(e.mem _ _).mpr ck,e.j B,bν,fun x xb => ?_⟩
  obtain ⟨a,ab,rfl⟩ := (e.members _ _).mp xb
  exact (read _ (bz _ ab)).trans (congrArg e.j (constant _ (bc _ ab)))

end IU13B1.Large
