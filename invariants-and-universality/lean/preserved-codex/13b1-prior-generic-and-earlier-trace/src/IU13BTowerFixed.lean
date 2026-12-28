import IU13BTowerBounded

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


theorem Sequence.locality (a : Sequence M F d π ρ κ μ P S i ν)
    (b : Sequence M F d π s κ μ P S j m)
    (m₀ : M.Map d F M.omega) (t : M.mem n M.omega)
    (same : ∀ x y, M.mem x n → M.mem y n → (Bit M π ρ x y ↔ Bit M π s x y)) :
    M.app i n = M.app j n ∧ M.app ν n = M.app m n := by
  obtain ⟨e,u₀⟩ := a.2.2 _ t
  obtain ⟨r,v₀⟩ := b.2.2 _ t
  have eq := M.laws.ext _ _ (fun k => (e k).trans (r k).symm)
  refine ⟨eq,M.laws.ext _ _ ?_⟩
  intro R
  rw [u₀ R,v₀ R,finite_row e m₀ same,eq]

def Scan (M : ZFCModel.{0}) (F d π κ μ P S L T β x : M.obj) :=
  ∃ ρ i ν, real M ρ ∧ Fits M F d ρ x P L ∧
    Sequence M F d π ρ κ μ P S i ν ∧ ¬ FallAt M κ P T i ν β

theorem scan (m₀ : M.Map d F M.omega) (di : M.InjOn d F) (b : M.Onto d F M.omega)
    (z : Index M F d π κ μ P L) (o : M.Ordinal κ) (u₀ : Ultra M κ μ) (l : Normal M κ μ)
    (w₀ : M.mem M.omega κ) (e : Dictionary M F d κ μ P S)
    (t : M.Product M.omega (M.power P) T) (c : Ceiling M T β) (x : M.obj) :
    Test M F d x κ P L ↔ Scan M F d π κ μ P S L T β x := by
  constructor
  · rintro ⟨ρ,k,q,r⟩
    obtain ⟨i,ν,a⟩ := series e m₀ di b o u₀ l w₀ (z.accept k q) z.1
    exact ⟨_,_,_,k,q,a,fun h => (solovay a m₀ di z o u₀ l w₀ k q t).1.mp r
      ((bounded_drop c a z.1 t).mpr h)⟩
  rintro ⟨ρ,i,ν,k,q,a,h⟩
  exact ⟨_,k,q,(solovay a m₀ di z o u₀ l w₀ k q t).1.mpr (fun r =>
    h ((bounded_drop c a z.1 t).mp r))⟩

end IU13B1.Towers
