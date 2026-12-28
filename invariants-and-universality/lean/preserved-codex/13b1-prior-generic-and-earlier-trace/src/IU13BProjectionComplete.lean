import IU13BProjectionImage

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


theorem Push.ultra (i : Push M κ μ f U) (u : Ultra M κ μ)
    (h : Free M κ μ f) : Ultra M κ U := by
  refine ⟨i.base u h,?_,fun _ s => i.decision u h.1 s,?_⟩
  · intro X Y t s y
    obtain ⟨_,B,k,l⟩ := (i _).mp t
    exact (i _).mpr ⟨y,B,k,fun _ b => s _ (l _ b)⟩
  intro d g k m
  obtain ⟨_,t⟩ := M.relate d μ (push f (M.env g))
    (fun s => ∃ X, M.atPair (s 3) (s 0) X ∧ ∀ y, M.mem y (s 1) →
      ∃ v, M.atPair (s 2) y v ∧ M.mem v X) (by int16410)
  change M.Rel d μ _ (fun a Y => ∃ X, M.atPair g a X ∧ ∀ y, M.mem y Y →
    ∃ v, M.atPair f y v ∧ M.mem v X) at t
  obtain ⟨r,n,w⟩ := select t (by
    intro a b
    obtain ⟨_,Y,v,l⟩ := (i _).mp (m.2 _ b).1
    exact ⟨Y,v,_,(m.2 _ b).2,fun _ z => ⟨_,(h.1.2 _ (u.sets _ v _ z)).2,l _ z⟩⟩)
  obtain ⟨X,x,j⟩ := u.complete _ _ k n
  obtain ⟨B,s⟩ := M.cut κ (push X (M.env f))
    (fun a => ∃ y, M.mem y (a 1) ∧ M.atPair (a 2) y (a 0)) (by int16410)
  change ∀ z, M.mem z B ↔ M.mem z κ ∧ ∃ y, M.mem y X ∧ M.atPair f y z at s
  refine ⟨B,(i _).mpr ⟨fun _ b => ((s _).mp b).1,X,x,?_⟩,?_⟩
  · intro y hy
    have l := h.1.2 _ (u.sets _ x _ hy)
    exact (s _).mpr ⟨l.1,y,hy,l.2⟩
  intro a b z c
  obtain ⟨_,y,hy,eq⟩ := (s _).mp c
  obtain ⟨Z,e,l⟩ := w _ b
  obtain ⟨v,v₀,v₁⟩ := l _ (j _ b _ hy)
  rw [map_at m e,←map_at h.1 eq,map_at h.1 v₀]
  exact v₁

end IU13B1.Projection
