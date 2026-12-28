import IU13BProjectionSingleton

namespace IU13B1.Projection
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B.ModelBT.Wadge.Rank IU13B.ModelBT.Wadge.Rank.Height
variable {M : ZFCModel.{0}}
variable {X Y U V F H W I A B C E D P R S T J L Q Z : M.obj}
variable {d k r s t b x y a z i j n h e u v w f g p q α β δ κ μ : M.obj}
set_option maxHeartbeats 3000000


def Falling (M : ZFCModel.{0}) (F d x κ f : M.obj) :=
  M.Map f F κ ∧ ∀ s t, M.mem s F → M.mem t F → present M d x s → present M d x t →
    child M M.omega s t → M.mem (M.app f t) (M.app f s)

theorem ordinals (w : words M F) (m : M.Map d F M.omega) (inj : M.InjOn d F)
    (wf : WF M F d W) (k : M.mem x W) :
    ∃ f, Falling M F d x M.omegaOne f := by
  obtain ⟨Y,y⟩ := M.map_space M.omega M.omega
  have sub : M.sub (M.singleton x) W := by
    intro a h
    have e : a = x := ((M.laws.pair_spec _ _ _).mp h).elim id id
    exact e.symm ▸ k
  obtain ⟨β,J,v,b₀,_,c,_⟩ := analytic_ranks w m inj wf (one_tree ((wf _).mp k).1 y) sub
  have u : M.mem x (M.singleton x) := (M.laws.pair_spec _ _ _).mpr (.inl rfl)
  obtain ⟨_,r⟩ := M.relate F M.omegaOne (push x (push d (M.env v)))
    (fun s => present M (s 3) (s 2) (s 0) → ∃ p, p = M.ordered (s 2) (s 0) ∧
      M.atPair (s 4) p (s 1)) (by unfold present; int16410)
  change M.Rel F M.omegaOne _ (fun s i => present M d x s →
    ∃ p, p = M.ordered x s ∧ M.atPair v p i) at r
  obtain ⟨f,l,rule⟩ := select r (by
    intro s _
    by_cases h : present M d x s
    · obtain ⟨e,j⟩ := c.map.2 _ ((c.domain _).mpr ⟨x,s,u,h,rfl⟩)
      exact ⟨_,M.laws.omegaOne_spec.1.1.1 _ b₀ _ e,fun _ => ⟨_,rfl,j⟩⟩
    exact ⟨_,b₀,fun a => (h a).elim⟩)
  have eq (s) (h : M.mem s F) (n : present M d x s) : M.app f s = value M v x s := by
    obtain ⟨p,rfl,i⟩ := rule s h n
    exact (map_at c.map i).symm
  refine ⟨f,l,?_⟩
  intro s t i j hs ht e
  rw [eq s i hs,eq t j ht]
  exact (c.equation _ _ u hs _).mpr ⟨t,e,ht,.inl rfl⟩

end IU13B1.Projection
