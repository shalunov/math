import IU4101GroundRegular
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101CodedForce.Ground
open IU4102 IU4103
universe u
variable {V : Type u} [Membership V V]

/-- A ground comparison made on some rectangle along the two filters. -/
def HitCommon (X Y F H i x y : V) : Prop :=
  ∃ p q, p ∈ F ∧ q ∈ H ∧ Common X Y i x y p q

theorem HitCommon.symm {X Y F H i x y : V} (h : HitCommon X Y F H i x y) :
    HitCommon Y X H F i y x := by
  obtain ⟨p,q,pf,qh,c⟩ := h
  exact ⟨q,p,qh,pf,c.symm⟩

structure HitRules (w a L K T U X Y F H : V) : Prop where
  zero : ∀ i x y, i ∈ a → x ∈ w → y ∈ w → void i →
    (HitCommon X Y F H i x y ↔ ∀ b, b ∈ w →
      ((∃ p, p ∈ F ∧ rel T x b p) ↔ ∃ q, q ∈ H ∧ rel U y b q))
  step : ∀ i x y j, i ∈ a → x ∈ w → y ∈ w → succ j i →
    (HitCommon X Y F H i x y ↔ (∀ n u, rel K x n u →
      ∃ m v, rel K y m v ∧ HitCommon X Y F H j u v) ∧
      ∀ m v, rel K y m v → ∃ n u, rel K x n u ∧ HitCommon X Y F H j u v)
  limit : ∀ i x y, i ∈ a → x ∈ w → y ∈ w → lim i →
    (HitCommon X Y F H i x y ↔ ∀ n j u v, rel L i n j →
      rel K x n u → rel K y n v → HitCommon X Y F H j u v)

end IU4101CodedForce.Ground
