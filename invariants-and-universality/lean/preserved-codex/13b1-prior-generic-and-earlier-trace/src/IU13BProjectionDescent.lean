import IU13BProjectionOrdinals

namespace IU13B1.Projection
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B.ModelBT.Wadge.Rank IU13B.ModelBT.Wadge.Rank.Height
variable {M : ZFCModel.{0}}
variable {X Y U V F H W I A B C E D P R S T J L Q Z : M.obj}
variable {d k r s t b x y a z i j n h e u v w f g p q α β δ κ μ : M.obj}
set_option maxHeartbeats 3000000


theorem Falling.no_branch (h : Falling M F d x κ f) (w : words M F) :
    ¬branch M M.omega d x := by
  rintro ⟨b,b₀,g⟩
  obtain ⟨B,p⟩ := M.cut κ (push M.omega (push b (M.env f)))
    (fun e => ∃ i s, M.mem i (e 1) ∧ M.Map s i (e 1) ∧ M.sub s (e 2) ∧
      M.atPair (e 3) s (e 0)) (by sets16410)
  change ∀ j, M.mem j B ↔ M.mem j κ ∧ ∃ i s, M.mem i M.omega ∧ M.Map s i M.omega ∧
    M.sub s b ∧ M.atPair f s j at p
  have k (i s) (r : M.mem i M.omega) (u : M.Map s i M.omega) (t : M.sub s b) :
      M.mem (M.app f s) B := by
    obtain ⟨l,v⟩ := h.1.2 _ ((w _).mpr ⟨i,r,u⟩)
    exact (p _).mpr ⟨l,_,_,r,u,t,v⟩
  have z := M.laws.infinity.1.1
  obtain ⟨u,_,u₀,u₁,_⟩ := g _ z
  obtain ⟨α,c,l⟩ := M.laws.foundation B (nonempty_set (k _ _ z u₀ u₁))
  obtain ⟨_,i,s,r,m,t,j⟩ := (p _).mp c
  obtain ⟨s',y,ms,ts,ds,ys⟩ := g _ r
  have eq : s = s' := prefix_unique b₀ b₀ m ms t ts (fun _ _ => rfl)
  subst s'
  have n := M.laws.infinity.1.2 _ r
  obtain ⟨q,v,mq,tq,dq,yq⟩ := g _ n
  have a : M.sub s q := by
    intro a ma
    obtain ⟨i,e,rfl⟩ := m.1 _ ma
    obtain ⟨_,u⟩ := mq.2 _ ((M.mem_succ _ _).mpr (.inl e))
    have y := (map_at b₀ (t _ ma)).symm.trans (map_at b₀ (tq _ u))
    rw [y]
    exact u
  rw [←map_at h.1 j] at l
  exact l _ (h.2 _ _ ((w _).mpr ⟨i,r,m⟩) ((w _).mpr ⟨_,n,mq⟩) ⟨y,ds,ys⟩ ⟨v,dq,yq⟩
    ⟨i,_,r,rfl,m,mq,a⟩) (k _ _ n mq tq)

theorem ranked_iff (w : words M F) (m : M.Map d F M.omega) (inj : M.InjOn d F)
    (wf : WF M F d W) (hx : real M x) :
    M.mem x W ↔ valid M F d x ∧ ∃ f, Falling M F d x M.omegaOne f := by
  constructor
  · exact fun k => ⟨((wf _).mp k).2.1,ordinals w m inj wf k⟩
  rintro ⟨v,f,l⟩
  exact (wf _).mpr ⟨hx,v,l.no_branch w⟩

end IU13B1.Projection
