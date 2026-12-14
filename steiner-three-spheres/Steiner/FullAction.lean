module
public import Steiner.OrderEight
public import Mathlib.GroupTheory.Perm.Sign

@[expose] public section

namespace Steiner.Arithmetic
open MulAction Set Equiv Equiv.Perm
open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X] [Finite X] [DecidableEq X]

omit [Finite X] in
lemma swapChain (H : Subgroup (Perm X)) {x y z : X}
    (h : swap x y ∈ H) (k : swap y z ∈ H) : swap x z ∈ H := by
  by_cases hx : x = y
  · rwa [hx]
  by_cases hz : x = z
  · simp [hz]; exact H.one_mem
  rw [swap_comm,← swap_mul_swap_mul_swap hx hz]
  exact H.mul_mem (H.mul_mem k h) k

lemma primitiveSwap [IsPreprimitive G X] {g : G}
    (hs : ((toPermHom G X) g).IsSwap) : Function.Surjective (toPermHom G X) := by
  let H := (toPermHom G X).range
  obtain ⟨a,b,ne,he⟩ := hs
  let B : Set X := {z | swap a z ∈ H}
  have ha : a ∈ B := by simp [B]; exact H.one_mem
  have hb : b ∈ B := ⟨g,he⟩
  have permute {x y : X} (hx : x ∈ B) (hy : y ∈ B) : swap x y ∈ H :=
    swapChain H (y:=a) (by rw [swap_comm]; exact hx) hy
  have ih : IsBlock G B := by
    apply isBlock_iff_smul_eq_of_mem.mpr
    intro t x hx ht
    apply eq_of_subset_of_ncard_le _ (ncard_smul_set t _).ge
    apply smul_set_subset_iff.mpr
    intro y hy
    apply swapChain H ht
    have hg : (toPermHom G X) t ∈ H := ⟨t,rfl⟩
    have hc := H.mul_mem (H.mul_mem hg (permute hx hy)) (H.inv_mem hg)
    rw [mul_swap_eq_swap_mul,mul_inv_cancel_right] at hc
    exact hc
  have hu := ih.subsingleton_or_eq_univ.resolve_left (fun he => ne (he ha hb))
  have hall (x : X) : x ∈ B := by rw [hu]; exact mem_univ _
  intro f
  suffices f ∈ H from this
  induction f using swap_induction_on with
  | one => exact H.one_mem
  | swap_mul f x y _ ih => exact H.mul_mem (permute (hall x) (hall y)) ih

lemma eightFull [Finite G] [FaithfulSMul G X] [IsPretransitive G X] (hX : Nat.card X = 8)
    (hG : 5 ∣ Nat.card G) {g : G} (hs : ((toPermHom G X) g).IsSwap) :
    Function.Surjective (toPermHom G X) := by
  classical
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨t,ht⟩ := exists_prime_orderOf_dvd_card' 5 hG
  have hne : t ≠ 1 := by intro h; rw [h,orderOf_one] at ht; contradiction
  let H := Subgroup.zpowers t
  have hp : IsPGroup 5 H := IsPGroup.of_card (n:=1) (by rw [Nat.card_zpowers,ht,pow_one])
  have hf : fixedPoints H X ≠ univ := faithfulFixed H (by
    intro eq
    have hm : t ∈ H := Subgroup.mem_zpowers t
    rw [eq,Subgroup.mem_bot] at hm; contradiction)
  obtain ⟨x,hx⟩ := (Set.ne_univ_iff_exists_notMem _).mp hf
  let : IsPreprimitive G X := primitiveEight hX H hp hx
  exact primitiveSwap hs

/-- Identify a transposition after reduction. Distinct reduced values
exhaust the eight roots, so reduction loses no information. -/
lemma fromResidual {E : Type*} [Field E] {P Q : Set E} (hn : Nat.card X = 8)
    (hP : P.ncard = 6) (hQ : Q.ncard = 2) (fp : P.Finite) (fq : Q.Finite)
    (h₁ : ∀ y ∈ P, y^(19^5) = y) (h₂ : ∀ y ∈ Q, y^(19^5) ≠ y)
    (φ : X → E) (s : Perm X) (hφ : ∀ x, φ (s x) = (φ x)^(19^5))
    (hl : ∀ y ∈ P ∪ Q, ∃ x, φ x = y) : s.IsSwap := by
  classical
  let := Fintype.ofFinite X
  have hd : Disjoint P Q := disjoint_left.mpr fun _ hy hz => h₂ _ hz (h₁ _ hy)
  have ht : (P ∪ Q).ncard = 8 := by rw [ncard_union_eq hd fp fq,hP,hQ]
  have hs : P ∪ Q ⊆ φ '' univ := by rw [image_univ]; exact hl
  have hi : (φ '' univ).ncard ≤ (P ∪ Q).ncard :=
    (ncard_image_le (f:=φ) (toFinite univ)).trans (by rw [ncard_univ,hn,ht])
  have he := eq_of_subset_of_ncard_le hs hi
  have inj : Function.Injective φ := injOn_univ.mp (injOn_of_ncard_image_eq
    (by rw [← he,ht,ncard_univ,hn]))
  have eq : φ '' (s.support : Set X) = Q := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      have hm : φ x ∈ P ∪ Q := by rw [he]; exact mem_image_of_mem _ (mem_univ x)
      exact hm.resolve_left (fun h => (mem_support.mp hx) (inj ((hφ _).trans (h₁ _ h))))
    intro h
    obtain ⟨x,rfl⟩ := hl y (Or.inr h)
    refine ⟨x,mem_support.mpr ?_,rfl⟩
    intro hx
    exact h₂ _ h ((hφ _).symm.trans (congrArg φ hx))
  rw [card_support_eq_two.symm,← ncard_coe_finset,← ncard_image_of_injective _ inj,eq,hQ]

end Steiner.Arithmetic
