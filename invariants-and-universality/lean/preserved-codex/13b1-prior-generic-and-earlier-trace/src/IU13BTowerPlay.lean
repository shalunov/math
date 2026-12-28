import IU13BTowerFalling

namespace IU13B1.Towers
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B.ModelBT.Wadge.Rank IU13B.ModelBT.Wadge.Rank.Height
variable {M : ZFCModel.{0}}
variable {X Y U V F H W I A B C E D P R S T J L Q Z : M.obj}
variable {d k r s t b x y a z i j n h e u v w f g p q α β δ κ μ : M.obj}
set_option maxHeartbeats 3000000

open IU13B1.Large IU13B1.Derived
variable {b₀ a₀ R₀ X₀ A₀ f₀ : M.obj}

open IU13B1.Projection IU16410.ZFCModel.Bank13B2 IU13B2.Dyadic.Fragment
variable {m Z₀ R₁ X₁ g₀ t₀ Y₀ E₀ ν : M.obj}


def Certified (M : ZFCModel.{0}) (κ μ F d k r x y a : M.obj) :=
  ∃ z, BadTree M F d k r x y a z ∧ Rated M F d z κ μ

def Witness (M : ZFCModel.{0}) (κ μ F d k r s x e u v : M.obj) :=
  ∃ a b f, real M a ∧ real M b ∧ M.Map f M.omega M.omega ∧
    (∀ n, M.mem n M.omega → Stage M e u v a b f n) ∧
    ((∃ z, M.Map z M.omega M.omega ∧ pathCheck M F d x z ∧
       ∃ p, M.Map p M.omega M.omega ∧ Certified M κ μ F d k r a b p) ∨
     (valid M F d x ∧ Rated M F d x κ μ ∧
       ∃ p, M.Map p M.omega M.omega ∧ Certified M κ μ F d k s a b p))

theorem certified (o : M.Ordinal κ) (m : Ultra M κ μ) (l : Normal M κ μ)
    (w : M.mem M.omega κ) : Certified M κ μ F d k r x y a ↔
      Projection.Certificate M κ F d k r x y a := by
  unfold Certified Projection.Certificate
  apply exists_congr
  intro z
  rw [rated o m l w]
  exact ⟨fun ⟨b,_,p⟩ => ⟨_,b,p⟩,fun ⟨_,b,p⟩ => ⟨b,_,p⟩⟩

theorem witness (o : M.Ordinal κ) (m : Ultra M κ μ) (l : Normal M κ μ)
    (w : M.mem M.omega κ) :
    Witness M κ μ F d k r s x e u v ↔ Replay M κ F d k r s x e u v := by
  unfold Witness Replay Choices
  simp only [certified o m l w,rated o m l w]

def Both (M : ZFCModel.{0}) (κ μ F d k r s Q : M.obj) :=
  ∀ x e u v, real M x → real M e → real M u → real M v →
    (M.atPair Q (M.ordered x e) (M.ordered u v) ↔
      M.sub u e ∧ M.sub v e ∧ Witness M κ μ F d k r s x e u v) ∧
    (¬M.atPair Q (M.ordered x e) (M.ordered u v) ↔
      ¬M.sub u e ∨ ¬M.sub v e ∨ Stops M e ∨ Witness M κ μ F d k s r x e u v)

theorem both (w : words M F) (m : M.Map d F M.omega) (inj : M.InjOn d F)
    (wf : WF M F d W) (c : complement M (M.power M.omega) W I)
    (o : M.Card κ) (m₀ : Ultra M κ μ) (l : Normal M κ μ)
    (y₀ : M.mem M.omega κ) (h : Outcomes M F d k r s Q) :
    Both M κ μ F d k r s Q := by
  intro x e u v hx he hu hv
  simp only [witness o.1 m₀ l y₀]
  exact signs w m inj wf c (measurable ⟨o,y₀,_,m₀⟩) h hx he hu hv

end IU13B1.Towers
