import IU862BitSets
import IU862LiftCutOpen

open IU16410 IU823FO IU882
noncomputable section
namespace IU862.Native.Bridge
universe u
open IU822Internal
variable {M : Model.{u}}

open IU822Internal.DiagProb IU862.Native.Arithmetic IU862.Native.Iteration.Raw

theorem seq_iff {F D : M.obj} : sequenceIn F D ↔ Maps M M.omega D F := by
  constructor
  · rintro ⟨w,hw,h⟩
    obtain rfl := omega_iff.mp hw
    exact graph_iff.mp h
  · exact fun h => ⟨_,native_omega M,graph_iff.mpr h⟩

theorem seq_union {F D : M.obj} (f : Maps M M.omega D F) (z : M.obj) :
    inUnion F z ↔ ∃ i : N M, M.mem z (IU823FO.read M F i.v) := by
  constructor
  · rintro ⟨x,B,hx,hb,hz⟩
    obtain rfl := ((app_read f).mp hb).2
    exact ⟨⟨x,nat_iff.mp hx⟩,hz⟩
  · rintro ⟨i,hi⟩
    exact ⟨i.v,_,nat_iff.mpr i.ok,(app_read f).mpr ⟨i.ok,rfl⟩,hi⟩

theorem lift_union {G F D : M.obj} (f : Maps M M.omega D F)
    (e : ∀ i : N M, IU823FO.read M F i.v = liftSet M (IU823FO.read M G i.v)) :
    unionOf F (liftSet M (RosterUnion M G)) := by
  intro z
  rw [mem_iff, liftSet_spec,rosterUnion_spec,seq_union f]
  have hx : M.mem (decode M z).v (C M) := (M.power_spec _ _).mpr (decode M z).sub
  rw [and_iff_right hx]
  constructor
  · rintro ⟨hz,i,hi⟩
    exact ⟨i,by rw [e,liftSet_spec]; exact ⟨hz,hi⟩⟩
  · rintro ⟨i,h⟩
    rw [e,liftSet_spec] at h
    exact ⟨h.1,i,h.2⟩

theorem lift_diff (B z : M.obj) :
    mem z (liftSet M (ClopenDiff M (C M) B)) ↔ binary z ∧ ¬ mem z (liftSet M B) := by
  have hx : M.mem (decode M z).v (C M) := (M.power_spec _ _).mpr (decode M z).sub
  rw [mem_iff, liftSet_spec,clopenDiff_spec,and_iff_right hx,mem_iff,liftSet_spec]
  exact and_congr_right fun h => by rw [and_iff_right h]

def translatedFamily (M : Model.{u}) :=
  collect M (fun B => cantorSubset B ∧ M.mem (pull M B) (ActualBorel M))

theorem translated_spec (B : M.obj) :
    M.mem B (translatedFamily M) ↔ cantorSubset B ∧ M.mem (pull M B) (ActualBorel M) := by
  apply collect_spec
  obtain ⟨s,e⟩ := sep (M.power (bits M)) ((vPull (V.root M)).mem (V.const (ActualBorel M)))
  refine ⟨s,fun t => (e t).trans (and_congr_left' ?_)⟩
  rw [M.power_spec]
  exact ⟨fun h x hx => (bits_spec _).mp (h x hx),fun h x hx => (bits_spec _).mpr (h x hx)⟩

theorem translated_lift {B : M.obj} (b : M.mem B (ActualBorel M)) :
    M.mem (liftSet M B) (translatedFamily M) :=
  (translated_spec _).mpr ⟨liftSet_sub _,by rw [pull_liftSet ((actualBorel_spec _).mp b).1];exact b⟩

theorem translated_sigma (M : Model.{u}) : cylinderSigma (translatedFamily M) := by
  have s := actualBorel_sigma M
  refine ⟨fun _ h => ((translated_spec _).mp h).1,?_,?_,?_⟩
  · intro z x hz hx
    obtain ⟨r,rfl⟩ := binary_iff.mp hz
    let n : N M := ⟨x,nat_iff.mp hx⟩
    exact ⟨_,translated_lift (clopen_is_borel (tapeCylinder_clopen n r)),liftSet_cylinder r n⟩
  · intro B hb
    obtain ⟨u,h⟩ := (translated_spec B).mp hb
    refine ⟨liftSet M (ClopenDiff M (C M) (pull M B)),translated_lift (s.2.2.1 _ h),fun z => ?_⟩
    rw [lift_diff,liftSet_pull u]
  · intro F hf
    have f := seq_iff.mp hf
    obtain ⟨G,g,e⟩ := IU882.realize M.omega (ActualBorel M) _
      (vPull ((V.const F).rd (V.root M))) (fun i hi => ((translated_spec _).mp (f.2 i hi)).2)
    refine ⟨_,translated_lift (s.2.2.2 G g),lift_union f ?_⟩
    intro i
    rw [e _ i.ok,liftSet_pull ((translated_spec _).mp (f.2 _ i.ok)).1]

theorem pull_borel (B : M.obj) (b : borel B) : M.mem (pull M B) (ActualBorel M) :=
  ((translated_spec _).mp (b.2 _ (translated_sigma M))).2

def nativeFamily (M : Model.{u}) (D : M.obj) :=
  collect M (fun B => M.sub B (C M) ∧ M.mem (liftSet M B) D)

theorem native_spec (D B : M.obj) :
    M.mem B (nativeFamily M D) ↔ M.sub B (C M) ∧ M.mem (liftSet M B) D := by
  apply collect_spec
  obtain ⟨s,e⟩ := sep (M.power (C M)) ((vLiftSet (V.root M)).mem (V.const D))
  exact ⟨s,fun t => (e t).trans (and_congr_left' (M.power_spec _ _))⟩

theorem native_cylinder {D : M.obj} (d : cylinderSigma D) (n : N M) (r : IU823FO.Real M) :
    M.mem (TapeCylinder M n r) (nativeFamily M D) := by
  obtain ⟨E,hE,c⟩ := d.2.1 (encode r) n.v (encode_binary r) (nat_iff.mpr n.ok)
  have eq : E = liftSet M (TapeCylinder M n r) :=
    M.ext _ _ fun z => (c z).trans ((liftSet_cylinder r n z).symm)
  exact (native_spec _ _).mpr ⟨(tapeCylinder_clopen _ _).1,eq ▸ hE⟩

theorem native_sigma {D : M.obj} (d : cylinderSigma D) : ModelSigma M (nativeFamily M D) := by
  refine ⟨fun _ b => (M.power_spec _ _).mpr ((native_spec _ _).mp b).1,?_,?_,?_⟩
  · have eq : TapeCylinder M 0 (blank M) = C M := by
      apply M.ext
      intro x
      rw [tapeCylinder_spec]
      exact and_iff_left (fun i h => (lt0 i h).elim)
    rw [←eq]
    exact native_cylinder d _ _
  · intro B hB
    obtain ⟨E,hE,u⟩ := d.2.2.1 _ ((native_spec D B).mp hB).2
    have eq : E = liftSet M (ClopenDiff M (C M) B) :=
      M.ext _ _ fun z => (u z).trans (lift_diff B z).symm
    exact (native_spec _ _).mpr ⟨fun x hx => ((clopenDiff_spec _ _ _).mp hx).1,eq ▸ hE⟩
  · intro G g
    obtain ⟨F,f,e⟩ := IU882.realize M.omega D _ (vLiftSet ((V.const G).rd (V.root M)))
      (fun i hi => ((native_spec _ _).mp (g.2 _ hi)).2)
    obtain ⟨E,hE,u⟩ := d.2.2.2 F (seq_iff.mpr f)
    have v := lift_union (G := G) f (fun i => e i.v i.ok)
    have eq : E = liftSet M (RosterUnion M G) :=
      M.ext _ _ fun z => (u z).trans (v z).symm
    exact (native_spec _ _).mpr ⟨fun x hx => ((rosterUnion_spec _ x).mp hx).1,eq ▸ hE⟩

theorem lift_borel {B : M.obj} (b : M.mem B (ActualBorel M)) : borel (liftSet M B) := by
  refine ⟨liftSet_sub _,fun D d => ?_⟩
  exact ((native_spec D B).mp ((actualBorel_cyl_iff B).mp b _ (native_sigma d)
    (native_cylinder d))).2

theorem borel_iff (B : M.obj) :
    borel B ↔ cantorSubset B ∧ M.mem (pull M B) (ActualBorel M) := by
  refine ⟨fun h => ⟨h.1,pull_borel B h⟩,fun ⟨h,p⟩ => ?_⟩
  have v := lift_borel p
  rwa [liftSet_pull h] at v

theorem translated_borel (M : Model.{u}) : borelFamily (translatedFamily M) :=
  ⟨translated_sigma M,fun B => (translated_spec B).trans (borel_iff B).symm⟩

end IU862.Native.Bridge
end
