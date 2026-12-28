import IU13BNativeSynchronizedStep
import IU13BNativeRelationWFInclusion

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 15000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B1.Large (sub_image)
open IU13B.ModelBT.Wadge.Projective (map_image)
namespace IU13B1.NativeProjection
variable {M E : ZFCModel.{0}} (e : Inclusion M E)

def PackedTrack.image (p : PackedTrack M) : PackedTrack E :=
  ⟨e.j p.n,e.j p.l,e.j p.r,e.j p.z,e.j p.a,e.j p.x,e.j p.g⟩

private theorem image_code (p : PackedTrack M) : (p.image e).code = e.j p.code :=
  by simp only [PackedTrack.image,PackedTrack.code,PackNode,e.ordered]

private theorem sub_iff_image {A B : M.obj} : E.sub (e.j A) (e.j B) ↔ M.sub A B :=
  ⟨fun s n hn => (e.mem n B).mp (s _ ((e.mem n A).mpr hn)),sub_image e⟩

private theorem bits_iff_image {t n p : M.obj} :
    BitsAt E (e.j t) (e.j n) (e.j p) ↔ BitsAt M t n p := by
  refine and_congr (sub_iff_image e) ⟨?_,?_⟩
  · intro h i hi
    exact (e.mem _ _).symm.trans ((h _ ((e.mem _ _).mpr hi)).trans (e.mem _ _))
  · intro h i hi
    obtain ⟨j,hj,rfl⟩ := (e.members _ _).mp hi
    exact (e.mem _ _).trans ((h _ hj).trans (e.mem _ _).symm)

theorem packed_tracks_image {κ T : M.obj} (h : PackedTracks M κ T) :
    PackedTracks E (e.j κ) (e.j T) := by
  intro x xt
  obtain ⟨y,yt,rfl⟩ := (e.members _ _).mp xt
  obtain ⟨p,q,nw,l,r,z,a,b,g⟩ := h _ yt
  refine ⟨p.image e, (congrArg e.j q).trans (image_code e p).symm,?_⟩
  exact ⟨e.natural ▸ (e.mem _ _).mpr nw,sub_image e l,sub_image e r,sub_image e z,
    sub_image e a,sub_image e b,map_image e g⟩

theorem packed_track_next_image (p q : PackedTrack M) :
    (p.image e).next (q.image e) ↔ p.next q := by
  unfold PackedTrack.next
  change (e.j q.n = E.succ (e.j p.n) ∧
    BitsAt E (e.j q.l) (e.j p.n) (e.j p.l) ∧
    BitsAt E (e.j q.r) (e.j p.n) (e.j p.r) ∧
    BitsAt E (e.j q.z) (e.j p.n) (e.j p.z) ∧
    BitsAt E (e.j q.a) (e.j p.n) (e.j p.a) ∧
    BitsAt E (e.j q.x) (e.j p.n) (e.j p.x) ∧ E.sub (e.j p.g) (e.j q.g)) ↔ _
  rw [←e.succ,bits_iff_image e,bits_iff_image e,bits_iff_image e,bits_iff_image e,bits_iff_image e,sub_iff_image e]
  exact and_congr ⟨e.inj _ _,congrArg e.j⟩ Iff.rfl

theorem synchronized_stock_image {κ T U H : M.obj}
    (t : PackedTracks M κ T) (u : PackedTracks M κ U)
    (h : ∀ s, M.mem s H ↔ SynchronizedNode M T U s) :
    ∀ s, E.mem s (e.j H) ↔ SynchronizedNode E (e.j T) (e.j U) s := by
  intro s
  constructor
  · intro sh
    obtain ⟨v,vh,rfl⟩ := (e.members _ _).mp sh
    obtain ⟨p,q,pt,qu,eq,n,l,r⟩ := (h _).mp vh
    refine ⟨p.image e,q.image e,?_ ,?_ ,?_ ,congrArg e.j n,congrArg e.j l,congrArg e.j r⟩
    · rw [image_code]
      exact (e.mem _ _).mpr pt
    · rw [image_code]
      exact (e.mem _ _).mpr qu
    · rw [image_code,image_code,←e.ordered,eq]
  · rintro ⟨p,q,pt,qu,rfl,n,l,r⟩
    obtain ⟨a,at',ea⟩ := (e.members _ _).mp pt
    obtain ⟨b,bu,eb⟩ := (e.members _ _).mp qu
    obtain ⟨p₀,pa,_⟩ := t _ at'
    obtain ⟨q₀,qb,_⟩ := u _ bu
    have p' : p₀.image e = p := PackedTrack.code_inj ((image_code e p₀).trans ((congrArg e.j pa).symm.trans ea))
    have q' : q₀.image e = q := PackedTrack.code_inj ((image_code e q₀).trans ((congrArg e.j qb).symm.trans eb))
    subst p
    subst q
    rw [image_code,image_code,←e.ordered,e.mem]
    exact (h _).mpr ⟨p₀,q₀,pa ▸ at',qb ▸ bu,rfl,e.inj _ _ n,e.inj _ _ l,e.inj _ _ r⟩

theorem synchronized_relation_image {T U H R : M.obj}
    (h : ∀ s, M.mem s H ↔ SynchronizedNode M T U s)
    (r : M.Rel H H R (SynchronizedNext M)) :
    E.Rel (e.j H) (e.j H) (e.j R) (SynchronizedNext E) := by
  constructor
  · intro s hs
    obtain ⟨x,hx,rfl⟩ := (e.members _ _).mp hs
    obtain ⟨a,b,ha,hb,rfl⟩ := r.1 _ hx
    exact ⟨_,_,(e.mem _ _).mpr ha,(e.mem _ _).mpr hb,e.ordered _ _⟩
  intro x y hx hy
  obtain ⟨X,Xh,rfl⟩ := (e.members _ _).mp hx
  obtain ⟨Y,Yh,rfl⟩ := (e.members _ _).mp hy
  refine (e.graph _ _ _).trans ((r.2 _ _ Xh Yh).trans ?_)
  obtain ⟨a,b,_,_,xe,_,_,_⟩ := (h _).mp Xh
  obtain ⟨c,d,_,_,ye,_,_,_⟩ := (h _).mp Yh
  rw [xe,ye,e.ordered,e.ordered,←image_code e a,←image_code e b,←image_code e c,←image_code e d,
    synchronized_next_iff,synchronized_next_iff,packed_track_next_image e,packed_track_next_image e]

end IU13B1.NativeProjection

