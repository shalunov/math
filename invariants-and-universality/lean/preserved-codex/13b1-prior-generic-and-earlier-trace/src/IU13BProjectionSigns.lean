import IU13BProjectionCertificates

namespace IU13B1.Projection
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B.ModelBT.Wadge.Rank IU13B.ModelBT.Wadge.Rank.Height
variable {M : ZFCModel.{0}}
variable {X Y U V F H W I A B C E D P R S T J L Q Z : M.obj}
variable {d k r s t b x y a z i j n h e u v w f g p q α β δ κ μ : M.obj}
set_option maxHeartbeats 3000000


def Replay (M : ZFCModel.{0}) (κ F d k r s x e u v : M.obj) :=
  ∃ a b f, real M a ∧ real M b ∧ M.Map f M.omega M.omega ∧
    (∀ n, M.mem n M.omega → Stage M e u v a b f n) ∧ Choices M κ F d k r s x a b

theorem replay (w : words M F) (m : M.Map d F M.omega) (inj : M.InjOn d F)
    (wf : WF M F d W) (c : complement M (M.power M.omega) W I)
    (l : M.sub M.omegaOne κ) (hx : real M x) :
    Play M F d k r s x e u v ↔ Replay M κ F d k r s x e u v := by
  unfold Play Replay
  simp only [choices w m inj wf c l hx]

theorem positive (w : words M F) (m : M.Map d F M.omega) (inj : M.InjOn d F)
    (wf : WF M F d W) (c : complement M (M.power M.omega) W I)
    (l : M.sub M.omegaOne κ)
    (p : M.Product (M.power M.omega) (M.power M.omega) P) (cd : complement M P A D)
    (a : Defines M A (Hit M M.omega k r)) (b : Defines M D (Hit M M.omega k s))
    (hx : real M x) (he : real M e) (hu : real M u) (hv : real M v) :
    winII M M.omega I A x e u v ↔ Replay M κ F d k r s x e u v :=
  (win_iff w m wf c p cd a b hx he hu hv).trans (replay w m inj wf c l hx)

theorem signs (w : words M F) (m : M.Map d F M.omega) (inj : M.InjOn d F)
    (wf : WF M F d W) (c : complement M (M.power M.omega) W I)
    (l : M.sub M.omegaOne κ) (a : Outcomes M F d k r s Q)
    (hx : real M x) (he : real M e) (hu : real M u) (hv : real M v) :
    (M.atPair Q (M.ordered x e) (M.ordered u v) ↔
      M.sub u e ∧ M.sub v e ∧ Replay M κ F d k r s x e u v) ∧
    (¬M.atPair Q (M.ordered x e) (M.ordered u v) ↔
      ¬M.sub u e ∨ ¬M.sub v e ∨ Stops M e ∨ Replay M κ F d k s r x e u v) := by
  simp only [←replay w m inj wf c l hx]
  exact a x e u v hx he hu hv

theorem measurable (h : IU13B1.Large.Measurable M κ) : M.sub M.omegaOne κ := by
  rcases M.laws.omegaOne_spec.2.2 _ h.1 h.2.1 with e|e
  · exact e ▸ (show M.sub M.omegaOne M.omegaOne from fun _ l => l)
  exact h.1.1.1 _ e

end IU13B1.Projection
