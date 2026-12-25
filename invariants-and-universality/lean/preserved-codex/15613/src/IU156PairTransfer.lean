module
public import IU156ThreeCore

/-! Theorem 15.6.1, p. 302. One and two variable tests in a 2-Engel member. -/
@[expose] public section
open scoped commutatorElement
universe u
namespace IU.Root.Ch17.JointGroups.Boundary.GroupThree
variable {G H : Type u} [Group G] [Group H]

theorem triple_dvd (x : G) (ho : orderOf x = 3) (n : ℤ) (hn : x^n = 1)
    (y : H) (hy : y^(3:ℕ) = 1) : y^n = 1 := by
  rw [← orderOf_dvd_iff_zpow_eq_one, ho] at hn
  obtain ⟨k,hk⟩ := hn
  rw [hk,zpow_mul,zpow_natCast,hy,one_zpow]

/-- Both repeated-entry triples vanish, so the class-two tests apply in
each subgroup on two generators. The order-three witness then detects
divisibility of the individual powers and the pair powers. -/
theorem pair_laws (he : ∀ x y : G, ⁅⁅x,y⁆,y⁆ = 1)
    (a b c : G) (ho : orderOf ⁅⁅a,b⁆,c⁆ = 3)
    (hH : ∀ x : H, x ^ (3:ℕ) = 1)
    (p : GroupWord) (hp : ∀ v : ℕ → G, p.eval v = 1) :
    (∀ i, ∀ x : G × H, x ^ p.power i = 1) ∧
    (∀ i j, i ≠ j → ∀ x y : G × H, ⁅x,y⁆ ^ p.pairs i j = 1) := by
  have hleft (x y : G) : Commute x ⁅x,y⁆ := by
    rw [← commutatorElement_inv]
    exact (commutatorElement_eq_one_iff_commute.mp (he y x)).symm.inv_right
  have test (x y : G) : (∀ i, x ^ p.power i = 1) ∧
      (∀ i j, i ≠ j → ⁅x,y⁆ ^ p.pairs i j = 1) := by
    let D := Subgroup.closure ({x,y} : Set G)
    have hd : ClassTwo D := by
      apply class_two_closure
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro u (rfl | rfl) v (rfl | rfl) w (rfl | rfl) <;>
        simp [he, (hleft _ _).symm.commutator_eq]
    have hr : ∀ v : ℕ → D, p.eval v = 1 := by
      intro v
      apply Subtype.ext
      change D.subtype (p.eval v) = 1
      rw [GroupWord.eval_map, hp]
    let X : D := ⟨x,Subgroup.subset_closure (by simp)⟩
    let Y : D := ⟨y,Subgroup.subset_closure (by simp)⟩
    obtain ⟨hu,hv⟩ := (p.tests hd).mp hr
    exact ⟨fun i => congrArg Subtype.val (hu i X),
      fun i j hij => congrArg Subtype.val (hv i j hij X Y)⟩
  constructor
  · intro i x
    exact Prod.ext ((test x.1 x.1).1 i)
      (triple_dvd _ ho _ ((test ⁅⁅a,b⁆,c⁆ c).1 i) x.2 (hH _))
  · intro i j hij x y
    have hn : ⁅⁅a,b⁆,c⁆ ^ p.pairs i j = 1 := by
      apply pow_natAbs_eq_one.mp
      rw [(hleft ⁅a,b⁆ c).commutatorElement_pow_left,
        pow_natAbs_eq_one.mpr ((test a b).2 i j hij),commutatorElement_one_left]
    exact Prod.ext ((test x.1 y.1).2 i j hij)
      (triple_dvd _ ho _ hn ⁅x.2,y.2⁆ (hH _))

#print axioms triple_dvd
#print axioms pair_laws
end IU.Root.Ch17.JointGroups.Boundary.GroupThree
