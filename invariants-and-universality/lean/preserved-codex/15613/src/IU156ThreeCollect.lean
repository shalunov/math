module
public import IU156ThreeCore
public import IU156Levi
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-! Theorem 15.6.1, lines 1176–1181. Collect first in the class-two
quotient, then in the central subgroup on the increasing triples. -/
@[expose] public section
open scoped commutatorElement Classical
universe u
namespace IU.Root.Ch17.JointGroups.Boundary.GroupThree
noncomputable section

variable {G : Type u} [Group G]

/-- An increasing triple of variable indices. -/
abbrev Index := {p : ℕ × ℕ × ℕ // p.1 < p.2.1 ∧ p.2.1 < p.2.2}

def val (v : ℕ → G) (i : Index) := ⁅⁅v i.val.1,v i.val.2.1⁆,v i.val.2.2⁆

def remainder (v : ℕ → G) := Subgroup.closure (Set.range (val v))

theorem mem_remainder (v : ℕ → G)
    (he : ∀ x y : G, ⁅⁅x,y⁆,y⁆ = 1) (hc : ∀ x y z : G, ⁅⁅x,y⁆,z⁆ = ⁅⁅z,x⁆,y⁆)
    (i j k : ℕ) : ⁅⁅v i,v j⁆,v k⁆ ∈ remainder v := by
  have direct (a b c : ℕ) (hab : a < b) (hbc : b < c) :
      ⁅⁅v a,v b⁆,v c⁆ ∈ remainder v :=
    Subgroup.subset_closure ⟨⟨(a,b,c),hab,hbc⟩,rfl⟩
  have reverse (a b c : ℕ) (hab : a < b) (hbc : b < c) :
      ⁅⁅v b,v a⁆,v c⁆ ∈ remainder v := by
    rw [hc,hc (v c) (v b),Levi.flip he]
    exact (remainder v).inv_mem (direct a b c hab hbc)
  rcases lt_trichotomy i j with hij|rfl|hji
  · rcases lt_trichotomy j k with hjk|rfl|hkj
    · exact direct i j k hij hjk
    · rw [he]; exact (remainder v).one_mem
    · rcases lt_trichotomy i k with hik|rfl|hki
      · rw [hc]; exact reverse i k j hik hkj
      · rw [hc,commutatorElement_self,commutatorElement_one_left]; exact (remainder v).one_mem
      · rw [hc]; exact direct k i j hki hij
  · rw [commutatorElement_self,commutatorElement_one_left]; exact (remainder v).one_mem
  · rcases lt_trichotomy i k with hik|rfl|hki
    · exact reverse j i k hji hik
    · rw [hc,commutatorElement_self,commutatorElement_one_left]; exact (remainder v).one_mem
    · rcases lt_trichotomy j k with hjk|rfl|hkj
      · rw [hc,hc (v k) (v i)]; exact direct j k i hjk hki
      · rw [he]; exact (remainder v).one_mem
      · rw [hc,hc (v k) (v i)]; exact reverse k j i hkj hji

theorem central (v : ℕ → G) (he : ∀ x y : G, ⁅⁅x,y⁆,y⁆ = 1) :
    remainder v ≤ Subgroup.center G := by
  unfold remainder
  rw [Subgroup.closure_le]
  rintro _ ⟨i,rfl⟩
  exact Subgroup.mem_center_iff.mpr fun t =>
    (commutatorElement_eq_one_iff_commute.mp (Levi.four he _ _ _ t)).symm.eq

theorem collect (v : ℕ → G) (he : ∀ x y : G, ⁅⁅x,y⁆,y⁆ = 1) (p : GroupWord)
    (h1 : ∀ i, ∀ x : G, x ^ p.power i = 1)
    (h2 : ∀ i j, i ≠ j → ∀ x y : G, ⁅x,y⁆ ^ p.pairs i j = 1) :
    p.eval v ∈ remainder v := by
  let := Subgroup.normal_of_le_center (central v he)
  let q := QuotientGroup.mk' (remainder v)
  let S := Subgroup.closure (Set.range (q ∘ v))
  let w : ℕ → S := fun i => ⟨q (v i), Subgroup.subset_closure ⟨i,rfl⟩⟩
  have hs : ClassTwo S := by
    apply class_two_closure
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _ ⟨k,rfl⟩
    simpa only [Function.comp_apply, ← map_commutatorElement] using
      (show q ⁅⁅v i,v j⁆,v k⁆ = 1 from
        (QuotientGroup.eq_one_iff _).mpr (mem_remainder v he (Levi.cycle he) i j k))
  have ha : ∀ i, ∀ x : S, x ^ p.power i = 1 := by
    intro i x
    apply Subtype.ext
    change (x : G ⧸ remainder v) ^ p.power i = 1
    obtain ⟨z,hz⟩ := QuotientGroup.mk'_surjective (remainder v) x.val
    rw [← hz,← map_zpow,h1,map_one]
  have hb : ∀ i j, i ≠ j → ∀ x y : S, ⁅x,y⁆ ^ p.pairs i j = 1 := by
    intro i j hij x y
    apply Subtype.ext
    change ⁅x.val,y.val⁆ ^ p.pairs i j = 1
    obtain ⟨a,ha⟩ := QuotientGroup.mk'_surjective (remainder v) x.val
    obtain ⟨b,hb⟩ := QuotientGroup.mk'_surjective (remainder v) y.val
    rw [← ha,← hb,← map_commutatorElement,← map_zpow,h2 i j hij,map_one]
  have e := congrArg S.subtype (((p.tests hs).mpr ⟨ha,hb⟩) w)
  rw [GroupWord.eval_map,map_one] at e
  apply (QuotientGroup.eq_one_iff _).mp
  change q (p.eval v) = 1
  rw [GroupWord.eval_map]
  exact e

local instance : CommGroup (Subgroup.center G) where
  __ := (inferInstance : Group (Subgroup.center G))
  mul_comm x y := Subtype.ext (Subgroup.mem_center_iff.mp y.property x)

def centralVal (v : ℕ → G) (he : ∀ x y : G, ⁅⁅x,y⁆,y⁆ = 1) (i : Index) :
    Subgroup.center G :=
  ⟨val v i, central v he (Subgroup.subset_closure ⟨i,rfl⟩)⟩

theorem collect_triples (v : ℕ → G) (he : ∀ x y : G, ⁅⁅x,y⁆,y⁆ = 1)
    (x : G) (hx : x ∈ remainder v) :
    ∃ (s : Finset Index) (n : Index → ℤ), ∀ t : Finset Index, s ⊆ t →
      x = ((∏ i ∈ t, centralVal v he i ^ n i : Subgroup.center G) : G) := by
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    refine ⟨{i},fun j => if j = i then 1 else 0,fun t ht => ?_⟩
    rw [Finset.prod_eq_single_of_mem i (ht (Finset.mem_singleton_self i))
      (fun j _ hj => by simp [hj])]
    simp only [↓reduceIte, zpow_one]
    rfl
  | one => exact ⟨∅,fun _ => 0,fun t _ => by simp⟩
  | mul x y _ _ h k =>
    obtain ⟨s,m,hm⟩ := h
    obtain ⟨r,n,hn⟩ := k
    refine ⟨s ∪ r,fun j => m j + n j,fun t ht => ?_⟩
    obtain ⟨hs,hr⟩ := Finset.union_subset_iff.mp ht
    rw [hm t hs,hn t hr]
    simp only [zpow_add,Finset.prod_mul_distrib,Subgroup.coe_mul]
  | inv x _ h =>
    obtain ⟨s,m,hm⟩ := h
    refine ⟨s,fun j => -m j,fun t ht => ?_⟩
    rw [hm t ht]
    simp only [zpow_neg,Finset.prod_inv_distrib,Subgroup.coe_inv]

#print axioms collect
#print axioms collect_triples
end
end IU.Root.Ch17.JointGroups.Boundary.GroupThree
