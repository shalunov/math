module
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.GroupTheory.GroupAction.Primitive
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Solvable

@[expose] public section

/-! A transitive faithful solvable permutation group of degree eight cannot
have order divisible by five. This direct proof needs no full classification
of subgroups of S₈ and no Frobenius cycle-type theorem. -/

namespace Steiner.Arithmetic
open MulAction Set
open scoped Pointwise commutatorElement

variable {G X : Type*} [Group G] [MulAction G X] [Finite X]

lemma orbitFive (H : Subgroup G) (hp : IsPGroup 5 H)
    {x : X} (hx : x ∉ fixedPoints H X) : 5 ≤ (orbit H x).ncard := by
  classical
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨k,hk⟩ := hp.card_orbit x
  rw [← Nat.card_coe_set_eq,hk]
  rcases k with _|k
  · have := Fintype.ofFinite (orbit H x)
    apply (hx _).elim
    rw [mem_fixedPoints_iff_card_orbit_eq_one,← Nat.card_eq_fintype_card,hk,pow_zero]
  rw [pow_succ]
  exact Nat.le_mul_of_pos_left _ (by positivity)

lemma primitiveEight [IsPretransitive G X] (hX : Nat.card X = 8)
    (H : Subgroup G) (hp : IsPGroup 5 H)
    {x : X} (hx : x ∉ fixedPoints H X) : IsPreprimitive G X := by
  apply IsPreprimitive.of_isTrivialBlock_base x
  intro B hxB hb
  by_cases h : B ∈ fixedPoints H (Set X)
  · right
    have hs : orbit H x ⊆ B := by
      rintro _ ⟨s,rfl⟩
      exact (smul_set_subset_iff.mp (mem_fixedPoints.mp h s).le) hxB
    have hm := (orbitFive H hp hx).trans (ncard_le_ncard hs)
    exact hb.eq_univ_of_card_lt (by omega)
  left
  have hs : orbit H B ⊆ orbit G B := by
    rintro _ ⟨s,rfl⟩
    exact ⟨s.val,rfl⟩
  have hm := (orbitFive H hp h).trans (ncard_le_ncard hs)
  exact hb.subsingleton_of_card_lt (by omega)

omit [Finite X] in
lemma faithfulFixed [FaithfulSMul G X] (H : Subgroup G) (h : H ≠ ⊥) :
    fixedPoints H X ≠ univ := by
  intro hfix
  obtain ⟨s,hs⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp h
  apply hs
  apply Subtype.ext
  apply eq_of_smul_eq_smul (α:=X)
  intro x
  change s • x = (1:G) • x
  rw [one_smul]
  exact mem_fixedPoints.mp (show x ∈ fixedPoints H X by rw [hfix]; trivial) s

/-- In an abelian transitive normal subgroup the fixed set of any subgroup is
a block: a translation preserving just one fixed point preserves the set. -/
lemma fixedBlock (H N : Subgroup G) [hn : N.Normal] [IsMulCommutative N]
    [IsPretransitive N X] : IsBlock N (fixedPoints H X) := by
  apply isBlock_iff_smul_eq_of_mem.mpr
  intro s x hx hs
  apply eq_of_subset_of_ncard_le _ (ncard_smul_set s _).ge
  apply smul_set_subset_iff.mpr
  intro y hy
  apply mem_fixedPoints.mpr
  intro g
  let z : N := ⟨g.val*s.val*g.val⁻¹,hn.conj_mem _ s.property _⟩
  have action (u : X) (hu : u ∈ fixedPoints H X) : z • u = g • s • u := by
    have eq : g.val • u = u := mem_fixedPoints.mp hu g
    change (g.val*s.val*g.val⁻¹) • u = g.val • s.val • u
    rw [mul_smul,mul_smul,inv_smul_eq_iff.mpr eq.symm]
  have e : z • x = s • x := (action x hx).trans (mem_fixedPoints.mp hs g)
  rw [← action y hy]
  obtain ⟨t,rfl⟩ := exists_smul_eq N x y
  rw [← mul_smul, mul_comm' z, mul_smul, e, ← mul_smul, mul_comm' t, mul_smul]

lemma abelianNormal (G : Type*) [Group G] [Group.IsSolvable G] (hne : (⊤ : Subgroup G) ≠ ⊥) :
    ∃ N : Subgroup G, N ≠ ⊥ ∧ N.Normal ∧ IsMulCommutative N := by
  classical
  have ex : ∃ n : ℕ, derivedSeries G n = ⊥ := Group.IsSolvable.solvable
  have he := Nat.find_spec ex
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find ex ≠ 0 by
    intro e; rw [e,derivedSeries_zero] at he; exact hne he)
  rw [hn,derivedSeries_succ] at he
  exact ⟨derivedSeries G n, Nat.find_min ex (show n < Nat.find ex by omega),
    derivedSeries_normal G n,Subgroup.commutator_self_eq_bot_iff.mp he⟩

theorem eightNotSolvable (X : Type*) [MulAction G X] [Finite X] [Finite G]
    [FaithfulSMul G X] [IsPretransitive G X] (hX : Nat.card X = 8)
    (hG : 5 ∣ Nat.card G) : ¬Group.IsSolvable G := by
  classical
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro hs
  obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' 5 hG
  have hne : g ≠ 1 := by intro h; rw [h,orderOf_one] at hg; contradiction
  let H := Subgroup.zpowers g
  have hp : IsPGroup 5 H := IsPGroup.of_card (n:=1) (by rw [Nat.card_zpowers,hg,pow_one])
  have hf : fixedPoints H X ≠ univ := faithfulFixed H (by
    intro eq
    have hm : g ∈ H := Subgroup.mem_zpowers g
    rw [eq,Subgroup.mem_bot] at hm; contradiction)
  have hlt := ncard_lt_ncard (ssubset_univ_iff.mpr hf)
  rw [ncard_univ,hX] at hlt
  have hmod := hp.card_modEq_card_fixedPoints X
  rw [hX,Nat.card_coe_set_eq] at hmod
  have h3 : (fixedPoints H X).ncard = 3 := by unfold Nat.ModEq at hmod; omega
  obtain ⟨x,hx⟩ := (Set.ne_univ_iff_exists_notMem _).mp hf
  let : IsPreprimitive G X := primitiveEight hX H hp hx
  obtain ⟨N,hN,hno,hc⟩ := abelianNormal G (by
    intro e
    have hm : g ∈ (⊤ : Subgroup G) := Subgroup.mem_top _
    rw [e,Subgroup.mem_bot] at hm; contradiction)
  let : IsPretransitive N X := IsQuasiPreprimitive.isPretransitive_of_normal
    (faithfulFixed N hN)
  have hd := (fixedBlock (X:=X) H N).ncard_dvd_card ((ncard_pos (Set.toFinite _)).mp (by omega))
  rw [h3,hX] at hd
  exact (by decide : ¬(3:ℕ) ∣ 8) hd

end Steiner.Arithmetic
