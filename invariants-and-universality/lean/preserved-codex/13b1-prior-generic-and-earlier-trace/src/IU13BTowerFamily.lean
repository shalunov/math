import IU13BTowerWindow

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


open IU13B2.Dyadic

def Reads (M : ZFCModel.{0}) (d π ρ A f : M.obj) :=
  ∀ i j a b x y, M.mem i A → M.mem j A → M.atPair d i a → M.atPair d j b →
    M.atPair f i x → M.atPair f j y → (M.mem x y ↔ Bit M π ρ a b)

theorem reads (m : M.Map d F M.omega) (s : M.sub A F) (l : M.Map f A κ) :
    Reads M d π ρ A f ↔ Diagram M d π ρ A f := by
  constructor
  · exact fun k i j u₀ v₀ => k i j _ _ _ _ u₀ v₀ (m.2 _ (s _ u₀)).2
      (m.2 _ (s _ v₀)).2 (l.2 _ u₀).2 (l.2 _ v₀).2
  intro t i j a b x y u₀ v₀ da db fx fy
  rw [←map_at m da,←map_at m db,←map_at l fx,←map_at l fy]
  exact t _ _ u₀ v₀

def Table (M : ZFCModel.{0}) (F d π κ μ L : M.obj) :=
  ∃ P T, M.Product F κ P ∧ M.Product (M.power M.omega) (M.power F) T ∧
    M.Rel T (M.power (M.power P)) L
      (fun t R => ∃ ρ A, t = M.ordered ρ A ∧ Row M κ μ d π ρ A R)

theorem table (m : M.Map d F M.omega) (π κ μ : M.obj) :
    ∃ L, Table M F d π κ μ L := by
  obtain ⟨P,h⟩ := M.cartesian F κ
  obtain ⟨T,t⟩ := M.cartesian (M.power M.omega) (M.power F)
  obtain ⟨L,l⟩ := M.relate T (M.power (M.power P)) (push d (push π (push κ (M.env μ))))
    (fun e => ∃ ρ A, e 0 = M.ordered ρ A ∧ ∃ f, M.Map f A (e 4) ∧
      Reads M (e 2) (e 3) ρ A f ∧ Big M (e 4) (e 5) A f (e 1))
    (by unfold Reads Bit Address Big Rising Change; sets16410)
  refine ⟨L,P,T,h,t,l.1,?_⟩
  intro p R i j
  rw [l.2 _ _ i j]
  apply exists_congr
  intro ρ
  apply exists_congr
  intro A
  apply and_congr_right
  intro eq
  have z : M.mem (M.ordered ρ A) T := eq ▸ i
  obtain ⟨_,_,_,r',e'⟩ := (t _).mp z
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e'
  have s := (M.laws.power_spec _ _).mp r'
  unfold Row
  apply exists_congr
  intro f
  apply and_congr_right
  intro y
  exact and_congr (reads (π := π) (ρ := ρ) m s y) Iff.rfl

end IU13B1.Towers
