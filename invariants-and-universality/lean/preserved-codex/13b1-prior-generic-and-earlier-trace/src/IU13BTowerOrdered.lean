import IU13BTowerPattern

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


def Laws (M : ZFCModel.{0}) (F κ μ f : M.obj) :=
  (∀ A B y z R S, M.sub B A → M.Map y B κ → M.Map z A κ → M.sub y z → M.sub z f →
    (∀ c t, M.Map c B κ → M.Map t A κ → M.sub c t → (M.mem c S ↔ M.mem t R)) →
    (At M κ μ B f S ↔ At M κ μ A f R)) ∧
  ∀ A, M.sub A F → ∀ n, M.mem n M.omega → M.AtMost A n →
    ∃ t p, M.mem t M.omega ∧ M.Map p A t ∧
      (∀ R, At M κ μ A f R ↔ Cell M A κ μ t p R) ∧
      (∀ R S, (∀ y, M.Map y A κ → (M.mem y S ↔ ¬M.mem y R)) →
        At M κ μ A f R ∨ At M κ μ A f S) ∧
      (∀ R, At M κ μ A f R → ∃ y, M.Map y A κ ∧ M.mem y R) ∧
      ∀ R S T, At M κ μ A f R → At M κ μ A f S →
        (∀ y, M.Map y A κ → M.mem y R → M.mem y S → M.mem y T) → At M κ μ A f T

theorem laws (o : M.Ordinal κ) (u : Ultra M κ μ) (l : Normal M κ μ)
    (w : M.mem M.omega κ) (e : M.Map f F κ) : Laws M F κ μ f := by
  constructor
  · intro A B y z R S _ y₀ z₀ c t r
    rw [at_iff e y₀ (fun _ h => t _ (c _ h)),at_iff e z₀ t]
    exact coherent u y₀ z₀ c r
  intro A a₁ n hn m₁
  obtain ⟨g,b,y⟩ := Wadge.restrict_map e a₁
  obtain ⟨t,p,s,i₀,p₀,q₀,j⟩ := Towers.sort o b m₁ hn
  have h := fun R => at_iff (R := R) (μ := μ) e b y
  exact ⟨_,_,i₀,p₀,fun R =>
    (h _).trans (cell o u l w i₀ b ⟨p₀,s,q₀,j⟩).symm,
    fun _ _ k₀ => (decides o u l w b m₁ hn k₀).imp (h _).mpr (h _).mpr,
    fun _ k₀ => actual o u b ((h _).mp k₀),
    fun _ _ _ e₁ e₂ t₁ => (h _).mpr (merge u ((h _).mp e₁) ((h _).mp e₂) t₁)⟩

end IU13B1.Towers
