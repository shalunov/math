import IU13BProjectionDescent

namespace IU13B1.Projection
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B.ModelBT.Wadge.Rank IU13B.ModelBT.Wadge.Rank.Height
variable {M : ZFCModel.{0}}
variable {X Y U V F H W I A B C E D P R S T J L Q Z : M.obj}
variable {d k r s t b x y a z i j n h e u v w f g p q α β δ κ μ : M.obj}
set_option maxHeartbeats 3000000


theorem Falling.raise (h : Falling M F d x β f) (s : M.sub β κ) : Falling M F d x κ f :=
  ⟨⟨h.1.1,fun _ hi => ⟨s _ (h.1.2 _ hi).1,(h.1.2 _ hi).2⟩⟩,h.2⟩

def Certificate (M : ZFCModel.{0}) (κ F d k r x y a : M.obj) :=
  ∃ z f, BadTree M F d k r x y a z ∧ Falling M F d z κ f

theorem certification (w : words M F) (m : M.Map d F M.omega) (inj : M.InjOn d F)
    (wf : WF M F d W) (s : M.sub M.omegaOne κ) :
    Certificate M κ F d k r x y a ↔
      ∀ b, M.Map b M.omega M.omega → Hit M M.omega k r x y a b := by
  constructor
  · rintro ⟨z,f,l,c⟩
    exact (bad_wf_iff w m inj wf l).mp ((wf z).mpr
      ⟨l.1,bad_tree_valid m inj l,c.no_branch w⟩)
  intro h
  obtain ⟨z,l⟩ := bad_tree m k r x y a
  obtain ⟨f,g⟩ := ordinals w m inj wf ((bad_wf_iff w m inj wf l).mpr h)
  exact ⟨z,f,l,g.raise s⟩

def Choices (M : ZFCModel.{0}) (κ F d k r s x a b : M.obj) :=
  (∃ z, M.Map z M.omega M.omega ∧ pathCheck M F d x z ∧
    ∃ p, M.Map p M.omega M.omega ∧ Certificate M κ F d k r a b p) ∨
  (valid M F d x ∧ (∃ f, Falling M F d x κ f) ∧
    ∃ p, M.Map p M.omega M.omega ∧ Certificate M κ F d k s a b p)

theorem choices (w : words M F) (m : M.Map d F M.omega) (inj : M.InjOn d F)
    (wf : WF M F d W) (c : complement M (M.power M.omega) W I)
    (l : M.sub M.omegaOne κ) (hx : real M x) :
    Match M F d x a b (Hit M M.omega k r) (Hit M M.omega k s) ↔
      Choices M κ F d k r s x a b := by
  have eq : M.mem x W ↔ ¬∃ z, M.Map z M.omega M.omega ∧ pathCheck M F d x z := by
    rw [←source_iff w m wf c hx,c,and_iff_right (show M.mem x (M.power M.omega) from hx),not_not]
  constructor
  · rintro ⟨i,p,z,_,u,v,h⟩
    by_cases e : i = M.empty
    · have y (q) (t : M.Map q M.omega M.omega) := (h _ t).resolve_right (fun b => b.1 e)
      exact .inl ⟨z,v,(y _ v).2.1,p,u,(certification w m inj wf l).mpr
        (fun q t => (y q t).2.2)⟩
    have y (q) (t : M.Map q M.omega M.omega) := (h _ t).resolve_left (fun b => e b.1)
    have g := eq.mpr (by rintro ⟨q,b,h⟩; exact (y _ b).2.1 h)
    obtain ⟨f,t⟩ := ordinals w m inj wf g
    exact .inr ⟨((wf _).mp g).2.1,⟨f,t.raise l⟩,p,u,(certification w m inj wf l).mpr
      (fun q t => (y q t).2.2)⟩
  rintro (⟨z,v,h,p,u,r⟩|⟨o,⟨f,h⟩,p,u,s⟩)
  · exact ⟨_,p,z,M.laws.infinity.1.1,u,v,fun q t => .inl ⟨rfl,h,(certification w m inj wf l).mp r q t⟩⟩
  have a₀ : M.mem M.empty M.one := (M.mem_succ _ _).mpr (.inr rfl)
  exact ⟨M.one,p,p,M.laws.infinity.1.2 _ M.laws.infinity.1.1,u,u,fun q t => .inr
    ⟨fun e => M.laws.empty_spec _ (e ▸ a₀),fun n => eq.mp ((wf _).mpr
      ⟨hx,o,h.no_branch w⟩) ⟨_,t,n⟩,(certification w m inj wf l).mp s q t⟩⟩

end IU13B1.Projection
