import IU13BTowerWeak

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


def Weak (M : ZFCModel.{0}) (F d π x κ μ : M.obj) :=
  ∃ ρ, real M ρ ∧ Stable M F d π ρ κ μ ∧ Accept M F d π ρ x κ μ

theorem weak (k : Grid M π) (m : M.Map d F M.omega) (v : M.InjOn d F)
    (o : M.Ordinal κ) (u : Ultra M κ μ) (l : Normal M κ μ) (w : M.mem M.omega κ) :
    Weak M F d π x κ μ ↔ ∃ f, Falling M F d x κ f := by
  constructor
  · rintro ⟨_,_,c,r⟩
    exact extract m v c r
  rintro ⟨f,i⟩
  obtain ⟨ρ,r,b⟩ := record k m v i.1
  exact ⟨ρ,r,stable o u l w i.1 b,accepts u i b⟩

theorem front (h : Slice M F d n A) (m : M.Map d F M.omega)
    (a : M.mem i A) : M.mem (M.app d i) n := by
  obtain ⟨_,_,k,b⟩ := (h _).mp a
  rwa [map_at m k]

theorem finite_row (h : Slice M F d n A) (m : M.Map d F M.omega)
    (e : ∀ i j, M.mem i n → M.mem j n → (Bit M π ρ i j ↔ Bit M π s i j)) :
    Row M κ μ d π ρ A R ↔ Row M κ μ d π s A R := by
  unfold Row
  apply exists_congr
  intro f
  apply and_congr_right
  intro _
  refine and_congr ?_ Iff.rfl
  unfold Diagram
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  apply imp_congr_right
  intro a₀
  apply imp_congr_right
  intro b₁
  rw [e _ _ (front h m a₀) (front h m b₁)]

theorem finite_demand (h : Slice M F d n A) (m : M.Map d F M.omega)
    (e : ∀ i, M.mem i n → (M.mem i x ↔ M.mem i y)) :
    Demand M M.omega D A d x R ↔ Demand M M.omega D A d y R := by
  have same (i) (a₀ : M.mem i A) : present M d x i ↔ present M d y i := by
    unfold present
    apply exists_congr
    intro j
    apply and_congr_right
    intro b₁
    exact e _ (map_at m b₁ ▸ front h m a₀)
  have aux (g) : Declines M M.omega A d x g ↔ Declines M M.omega A d y g := by
    constructor
    · exact fun z i j u₁ v₁ a₁ b₁ =>
        z i j u₁ v₁ ((same _ u₁).mpr a₁) ((same _ v₁).mpr b₁)
    exact fun z i j u₁ v₁ a₁ b₁ =>
      z i j u₁ v₁ ((same _ u₁).mp a₁) ((same _ v₁).mp b₁)
  unfold Demand
  simp only [aux]

end IU13B1.Towers
