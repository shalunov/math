import IU13BProjectionCritical

namespace IU13B1.Projection
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B.ModelBT.Wadge.Rank IU13B.ModelBT.Wadge.Rank.Height
variable {M : ZFCModel.{0}}
variable {X Y U V F H W I A B C E D P R S T J L Q Z : M.obj}
variable {d k r s t b x y a z i j n h e u v w f g p q α β δ κ μ : M.obj}
set_option maxHeartbeats 3000000

open IU13B1.Large IU13B1.Derived
variable {b₀ a₀ R₀ X₀ A₀ f₀ : M.obj}


def Push (M : ZFCModel.{0}) (κ μ f U : M.obj) :=
  ∀ X, M.mem X U ↔ M.sub X κ ∧ ∃ Y, M.mem Y μ ∧ ∀ y, M.mem y Y → M.mem (M.app f y) X

theorem image_measure (u : Ultra M κ μ) (m : M.Map f κ κ) : ∃ U, Push M κ μ f U := by
  obtain ⟨U,q⟩ := M.cut (M.power κ) (push μ (M.env f))
    (fun s => ∃ Y, M.mem Y (s 1) ∧ ∀ y, M.mem y Y →
      ∃ i, M.atPair (s 2) y i ∧ M.mem i (s 0)) (by int16410)
  refine ⟨U,?_⟩
  intro X
  rw [q,M.laws.power_spec]
  refine and_congr_right fun _ => exists_congr fun Y => and_congr_right fun b =>
    forall_congr' fun y => imp_congr_right fun h => ?_
  constructor
  · rintro ⟨_,v,l⟩
    rwa [map_at m v]
  exact fun a => ⟨_,(m.2 _ (u.sets _ b _ h)).2,a⟩

theorem Push.base (i : Push M κ μ f U) (u : Ultra M κ μ)
    (h : Free M κ μ f) : Base M κ U := by
  obtain ⟨B,b⟩ := u.nonempty
  refine ⟨⟨κ,(i _).mpr ⟨fun _ m => m,B,b,fun _ r => (h.1.2 _ (u.sets _ b _ r)).1⟩⟩,
    fun _ v => ((i _).mp v).1,?_,?_⟩
  · intro X t j
    obtain ⟨_,Y,v,w⟩ := (i _).mp t
    by_contra n
    apply h.2
    refine ⟨Y,j,v,?_⟩
    intro y hy
    have e : M.app f y = j := Classical.byContradiction fun z => n ⟨_,w _ hy,z⟩
    exact e ▸ (h.1.2 _ (u.sets _ v _ hy)).2
  intro X Y x y
  obtain ⟨s,A,a,p⟩ := (i _).mp x
  obtain ⟨_,C,c,q⟩ := (i _).mp y
  obtain ⟨T,t,d,e⟩ := u.inter _ _ a c
  obtain ⟨Z,l⟩ := M.cut X (M.env Y) (fun v => M.mem (v 0) (v 1)) (by int16410)
  have k : M.sub Z X := fun _ h => ((l _).mp h).1
  exact ⟨Z,(i _).mpr ⟨fun _ v => s _ (k _ v),T,t,fun _ v =>
    (l _).mpr ⟨p _ (d _ v),q _ (e _ v)⟩⟩,k,fun _ v => ((l _).mp v).2⟩

theorem Push.decision (i : Push M κ μ f U) (u : Ultra M κ μ)
    (h : M.Map f κ κ) (s : M.sub X κ) :
    M.mem X U ∨ ∃ Y, M.mem Y U ∧ ∀ x, M.mem x Y → ¬M.mem x X := by
  obtain ⟨B,b⟩ := M.cut κ (push f (M.env X))
    (fun v => ∃ z, M.atPair (v 1) (v 0) z ∧ M.mem z (v 2)) (by int16410)
  rcases u.decide B (fun _ t => ((b _).mp t).1) with k|⟨Y,v,e⟩
  · left
    refine (i _).mpr ⟨s,B,k,?_⟩
    intro y l
    obtain ⟨_,z,w,r⟩ := (b y).mp l
    change M.atPair f y z at w
    rw [map_at h w]
    exact r
  obtain ⟨C,c⟩ := M.cut κ (M.env X) (fun v => ¬M.mem (v 0) (v 1)) (by int16410)
  refine .inr ⟨C,(i _).mpr ⟨fun _ t => ((c _).mp t).1,Y,v,?_⟩,fun _ t => ((c _).mp t).2⟩
  intro y l
  have a := u.sets _ v _ l
  exact (c _).mpr ⟨(h.2 _ a).1,fun r => e _ l ((b _).mpr ⟨a,_,(h.2 _ a).2,r⟩)⟩

end IU13B1.Projection
