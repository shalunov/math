import IU13BTowerVisible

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

open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree
variable {π T₀ ρ s₀ i₀ k₀ p₀ : M.obj}


def HitAll (M : ZFCModel.{0}) (κ P L F d k r x y a : M.obj) :=
  ∃ z, BadTree M F d k r x y a z ∧ Test M F d z κ P L

def PlayCode (M : ZFCModel.{0}) (κ P L F d k r s x e u v : M.obj) :=
  ∃ a b f, real M a ∧ real M b ∧ M.Map f M.omega M.omega ∧
    (∀ n, M.mem n M.omega → Stage M e u v a b f n) ∧
    ((∃ z, M.Map z M.omega M.omega ∧ pathCheck M F d x z ∧
       ∃ p, M.Map p M.omega M.omega ∧ HitAll M κ P L F d k r a b p) ∨
     (valid M F d x ∧ Test M F d x κ P L ∧
       ∃ p, M.Map p M.omega M.omega ∧ HitAll M κ P L F d k s a b p))

def ReadBoth (M : ZFCModel.{0}) (κ P L F d k r s Q : M.obj) :=
  ∀ x e u v, real M x → real M e → real M u → real M v →
    (M.atPair Q (M.ordered x e) (M.ordered u v) ↔
      M.sub u e ∧ M.sub v e ∧ PlayCode M κ P L F d k r s x e u v) ∧
    (¬M.atPair Q (M.ordered x e) (M.ordered u v) ↔
      ¬M.sub u e ∨ ¬M.sub v e ∨ Stops M e ∨ PlayCode M κ P L F d k s r x e u v)

theorem read (a : Index M F d π κ μ P L) (g : Grid M π)
    (m : M.Map d F M.omega) (di : M.InjOn d F)
    (o : M.Ordinal κ) (j : Ultra M κ μ) (l : Normal M κ μ) (w : M.mem M.omega κ)
    (b : Both M κ μ F d k r s Q) : ReadBoth M κ P L F d k r s Q := by
  have eq (x) : Test M F d x κ P L ↔ Rated M F d x κ μ :=
    (recognized a g m di o j l w).trans (rated o j l w).symm
  intro x e u v hx he hu hv
  have y := b _ _ _ _ hx he hu hv
  unfold Witness Certified at y
  unfold PlayCode HitAll
  simp only [eq]
  exact y

def Tables (M : ZFCModel.{0}) (κ π F d k r s Q J : M.obj) :=
  ∃ μ P L, Ultra M κ μ ∧ Normal M κ μ ∧ Index M F d π κ μ P L ∧
    ReadBoth M κ P L F d k r s Q ∧ ReadBoth M κ P L F d k s r J

theorem tables (g : Grid M π) (m : M.Map d F M.omega) (di : M.InjOn d F)
    (o : M.Ordinal κ) (w : M.mem M.omega κ) (j : Ultra M κ μ) (l : Normal M κ μ)
    (b : Both M κ μ F d k r s Q) (c : Both M κ μ F d k s r J) :
    Tables M κ π F d k r s Q J := by
  obtain ⟨P,L,a⟩ := index m π κ μ
  exact ⟨_,_,_,j,l,a,read a g m di o j l w b,read a g m di o j l w c⟩

end IU13B1.Towers
