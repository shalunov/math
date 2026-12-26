import IU1077Multiplier

set_option autoImplicit false
open scoped Classical Pointwise
namespace IU1077
noncomputable section
open Subgroup Set

/-- Prime-exponent Tarski condition expressed only in the group operations
and the sizes of proper nontrivial subgroups. -/
structure Monster (J : Type) [Group J] (p : Nat.Primes) : Prop where
  infinite : Infinite J
  exponent : ∀ x : J, x ^ p.val = 1
  proper : ∀ H : Subgroup J, H ≠ ⊥ → H ≠ ⊤ → Nat.card H = p.val

namespace Monster
variable {J : Type} [Group J] {p : Nat.Primes}

theorem finite_cyclic (h : Monster J p) (x : J) : Finite (zpowers x) :=
  IsOfFinOrder.finite_zpowers (isOfFinOrder_iff_pow_eq_one.mpr
    ⟨p.val,p.property.pos,h.exponent x⟩)

theorem quasi (h : Monster J p) : QuasiFinite J := by
  intro H ht
  by_cases hb : H = ⊥
  · exact Nat.finite_of_card_ne_zero (by rw [hb,card_bot]; exact one_ne_zero)
  exact Nat.finite_of_card_ne_zero (by rw [h.proper H hb ht]; exact p.property.ne_zero)

theorem maximal (h : Monster J p) {H K : Subgroup J} (hb : H ≠ ⊥)
    (hle : H ≤ K) (ht : K ≠ ⊤) : H = K := by
  have := h.quasi K ht
  apply Subgroup.eq_of_le_of_card_ge hle
  have hK : K ≠ ⊥ := fun he => hb (eq_bot_iff.mpr (hle.trans he.le))
  have hH : H ≠ ⊤ := fun he => ht (top_unique (he.ge.trans hle))
  rw [h.proper H hb hH, h.proper K hK ht]

theorem simple (h : Monster J p) : IsSimpleGroup J := by
  have : Infinite J := h.infinite
  constructor
  intro N hn
  by_cases hb : N = ⊥
  · exact Or.inl hb
  right
  by_contra ht
  apply ht
  apply N.eq_top_iff'.mpr
  intro x
  have hf : Finite (N ⊔ zpowers x : Subgroup J) := by
    have hp := (finite_coe_iff.mp (h.quasi N ht)).mul
      (finite_coe_iff.mp (h.finite_cyclic x))
    apply finite_coe_iff.mpr
    exact hp.subset (fun _ hx => mem_sup_of_normal_left.mp hx)
  have he : N ⊔ zpowers x ≠ ⊤ := by
    intro eq
    have hc := Nat.card_pos (α := (N ⊔ zpowers x : Subgroup J))
    rw [eq,card_top,Nat.card_eq_zero_of_infinite] at hc
    exact (lt_irrefl _ hc)
  exact (h.maximal hb le_sup_left he).symm ▸
    (show x ∈ N ⊔ zpowers x from (show zpowers x ≤ N ⊔ zpowers x from le_sup_right) (mem_zpowers x))

theorem generators (h : Monster J p) : ∃ x y : J, Subgroup.closure ({x,y} : Set J) = ⊤ := by
  have : Infinite J := h.infinite
  obtain ⟨x,hx⟩ := exists_ne (1 : J)
  obtain ⟨y,_,hy⟩ := (infinite_univ (α := J)).exists_notMem_finite
    (finite_coe_iff.mp (h.finite_cyclic x))
  refine ⟨x,y,?_⟩
  let H := Subgroup.closure ({x,y} : Set J)
  have hl : zpowers x ≤ H := (zpowers_le.mpr (subset_closure (by simp)))
  have hb : zpowers x ≠ ⊥ := fun e => hx (mem_bot.mp (e ▸ mem_zpowers x))
  by_contra ht
  have he := h.maximal hb hl ht
  exact hy (he.ge (subset_closure (by simp)))

theorem fg (h : Monster J p) : Group.FG J := by
  obtain ⟨x,y,hxy⟩ := h.generators
  exact Group.fg_iff.mpr ⟨_,hxy,(finite_singleton _).insert _⟩

end Monster
end
end IU1077
