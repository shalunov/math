import IU13BTowerFixed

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


def SignedPlay (M : ZFCModel.{0}) (F d k r s x e u v : M.obj) (Y₁ : M.obj → Prop) :=
  ∃ a b f, real M a ∧ real M b ∧ M.Map f M.omega M.omega ∧
    (∀ n, M.mem n M.omega → Stage M e u v a b f n) ∧
    ((∃ z, M.Map z M.omega M.omega ∧ pathCheck M F d x z ∧
       ∃ p, M.Map p M.omega M.omega ∧ ∃ t, BadTree M F d k r a b p t ∧ Y₁ t) ∨
     (valid M F d x ∧ Y₁ x ∧
       ∃ p, M.Map p M.omega M.omega ∧ ∃ t, BadTree M F d k s a b p t ∧ Y₁ t))

def Interprets (M : ZFCModel.{0}) (F d k r s Q : M.obj) (Y₁ : M.obj → Prop) :=
  ∀ x e u v, real M x → real M e → real M u → real M v →
    (M.atPair Q (M.ordered x e) (M.ordered u v) ↔
      M.sub u e ∧ M.sub v e ∧ SignedPlay M F d k r s x e u v Y₁) ∧
    (¬M.atPair Q (M.ordered x e) (M.ordered u v) ↔
      ¬M.sub u e ∨ ¬M.sub v e ∨ Stops M e ∨ SignedPlay M F d k s r x e u v Y₁)

theorem read_scan (t : ReadBoth M κ P L F d k r s Q)
    (y₁ : M.obj → Prop) (p : ∀ x, Test M F d x κ P L ↔ y₁ x) :
    Interprets M F d k r s Q y₁ := by
  intro x e u v hx he hu hv
  have h₀ := t _ _ _ _ hx he hu hv
  unfold PlayCode HitAll at h₀
  simp only [p] at h₀
  exact h₀

def Systems (M : ZFCModel.{0}) (κ π F d k r s Q J : M.obj) :=
  ∃ μ P S L T β, Ultra M κ μ ∧ Normal M κ μ ∧ Index M F d π κ μ P L ∧
    M.AtMost S M.omega ∧ Dictionary M F d κ μ P S ∧ M.Product M.omega (M.power P) T ∧
    Ceiling M T β ∧ Interprets M F d k r s Q (Scan M F d π κ μ P S L T β) ∧
      Interprets M F d k s r J (Scan M F d π κ μ P S L T β)

theorem systems (m₀ : M.Map d F M.omega) (di : M.InjOn d F) (b : M.Onto d F M.omega)
    (o : M.Ordinal κ) (w₀ : M.mem M.omega κ)
    (e : Tables M κ π F d k r s Q J) : Systems M κ π F d k r s Q J := by
  obtain ⟨μ,P,L,j₀,l,z,q,h₀⟩ := e
  obtain ⟨S,u₀⟩ := dictionary m₀ κ μ P
  obtain ⟨T,t⟩ := M.cartesian M.omega (M.power P)
  obtain ⟨β,c⟩ := ceiling M T
  have y₀ := scan m₀ di b z o j₀ l w₀ u₀ t c
  exact ⟨μ,P,S,L,T,β,j₀,l,z,u₀.1,u₀,t,c,read_scan q _ y₀,read_scan h₀ _ y₀⟩

end IU13B1.Towers
