import IU13BNativeMSStageIdentity
import IU13BNativeActualRosterLocality
import IU13BNativeFiniteInclusion

namespace IU13B1.NativeProjection
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Loom
open IU13B2.Dyadic.InternalTree.Loom.ClosedCertificate
open IU13B1.Skipped
open IU13B1.Large IU11121.Extension
variable {M E : ZFCModel.{0}}

theorem full_receiving_real_has_old_prefix (e : Inclusion M E) {n : M.obj}
    (nw : M.mem n M.omega) (a : E.obj) :
    ∃ u, M.sub u n ∧ same E (e.j n) a (e.j u) := by
  obtain ⟨p,hp⟩ := E.cut (e.j n) (E.env a)
    (fun s => E.mem (s 0) (s 1)) (by sets16410)
  change ∀ j, E.mem j p ↔ E.mem j (e.j n) ∧ E.mem j a at hp
  have s : E.sub p (e.j n) := fun j h => ((hp j).mp h).1
  have nw' : E.mem (e.j n) E.omega := e.natural ▸ (e.mem _ _).mpr nw
  obtain ⟨u,us,_,rfl⟩ := inclusion_finite_old e s (finite_of_le (sub_bound s) nw')
  exact ⟨u,us,fun j jn => ⟨fun ja => (hp j).mpr ⟨jn,ja⟩,fun jp => ((hp j).mp jp).2⟩⟩

theorem number_cut_is_check {Q d n A : M.obj} (e : Inclusion M E)
    (nc : NumberCut M Q d n A) : NumberCut E (e.j Q) (e.j d) (e.j n) (e.j A) := by
  intro x
  constructor
  · intro xa
    obtain ⟨a,ha,rfl⟩ := (e.members _ _).mp xa
    obtain ⟨aq,j,jn,aj⟩ := (nc _).mp ha
    exact ⟨(e.mem _ _).mpr aq,_,(e.mem _ _).mpr jn,(e.graph _ _ _).mpr aj⟩
  · rintro ⟨xq,j,jn,xj⟩
    obtain ⟨a,aq,rfl⟩ := (e.members _ _).mp xq
    obtain ⟨k,kn,rfl⟩ := (e.members _ _).mp jn
    exact (e.mem _ _).mpr ((nc _).mpr ⟨aq,_,kn,(e.graph _ _ _).mp xj⟩)

theorem order_cut_is_check {R A B : M.obj} (e : Inclusion M E)
    (oc : OrderCut M R A B) : OrderCut E (e.j R) (e.j A) (e.j B) := by
  intro x
  constructor
  · intro xa
    obtain ⟨c,ca,rfl⟩ := (e.members _ _).mp xa
    obtain ⟨a,b,aa,ba,rfl,ab⟩ := (oc _).mp ca
    exact ⟨_,_,(e.mem _ _).mpr aa,(e.mem _ _).mpr ba,e.ordered _ _,(e.graph _ _ _).mpr ab⟩
  · rintro ⟨a,b,aa,ba,rfl,ab⟩
    obtain ⟨a,aOld,rfl⟩ := (e.members _ _).mp aa
    obtain ⟨b,bOld,rfl⟩ := (e.members _ _).mp ba
    rw [←e.ordered]
    exact (e.mem _ _).mpr ((oc _).mpr ⟨_,_,aOld,bOld,rfl,(e.graph _ _ _).mp ab⟩)

end IU13B1.NativeProjection
