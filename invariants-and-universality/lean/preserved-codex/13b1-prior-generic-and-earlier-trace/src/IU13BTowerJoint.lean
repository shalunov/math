import IU13BTowerCompatible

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


def Joint (M : ZFCModel.{0}) (κ π F d k r s Q J : M.obj) :=
  ∃ μ P S L T β, Ultra M κ μ ∧ Normal M κ μ ∧ Index M F d π κ μ P L ∧ M.AtMost S M.omega ∧
    Dictionary M F d κ μ P S ∧ M.Product M.omega (M.power P) T ∧ Ceiling M T β ∧
    (∀ U, M.mem U S → ∃ n A, M.mem n M.omega ∧ Slice M F d n A ∧ MeasureOn M κ A P U) ∧
    (∀ x ρ, real M ρ → Fits M F d ρ x P L →
      (∃ i ν, Sequence M F d π ρ κ μ P S i ν) ∧
      ∀ i ν, Sequence M F d π ρ κ μ P S i ν →
        Projects M κ P i ν ∧
        (∀ n, M.mem n M.omega → MeasureOn M κ (M.app i n) P (M.app ν n)) ∧
        (Threaded M F P κ i ν ↔ ¬FallAt M κ P T i ν β)) ∧
    Interprets M F d k r s Q (Scan M F d π κ μ P S L T β) ∧
    Interprets M F d k s r J (Scan M F d π κ μ P S L T β)

theorem joint (m₀ : M.Map d F M.omega) (di : M.InjOn d F) (t : M.Onto d F M.omega)
    (o : M.Ordinal κ) (w₀ : M.mem M.omega κ)
    (h : Systems M κ π F d k r s Q J) : Joint M κ π F d k r s Q J := by
  obtain ⟨μ,P,S,L,T,β,u₀,l,z,y,v₀,p,c,x₀,y₀⟩ := h
  refine ⟨μ,P,S,L,T,β,u₀,l,z,y,v₀,p,c,fun _ => v₀.measure m₀ di z.1 o u₀ l w₀,?_,x₀,y₀⟩
  intro x ρ hr q
  have k₁ := z.accept hr q
  refine ⟨series v₀ m₀ di t o u₀ l w₀ k₁ z.1,?_⟩
  intro i ν a
  refine ⟨a.projects m₀ di o u₀ l w₀ k₁,?_,?_⟩
  · intro n b
    obtain ⟨f,j₀,h₀⟩ := a.samples k₁ b
    exact (a.shows m₀ di o u₀ l w₀ b j₀ h₀).measure z.1
      ((M.laws.power_spec _ _).mp (a.1.2 _ b).1) o u₀ l w₀ j₀ (bound (a.2.2 _ b).1 m₀ di) b
  exact (solovay a m₀ di z o u₀ l w₀ hr q p).2.1.trans (not_congr (bounded_drop c a z.1 p))

end IU13B1.Towers
