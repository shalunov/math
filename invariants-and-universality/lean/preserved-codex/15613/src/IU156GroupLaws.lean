module
public import IU156GroupCollect
public import JointGroupsBoundedLawExact

/-! Theorem 15.6.1, printed p. 297. Normalize arbitrary identity sets
to the two exponent laws, with zero denoting no restriction. -/
@[expose] public section
open scoped commutatorElement
universe u
namespace IU.Root.Ch17.JointGroups.Boundary.GroupLaws
noncomputable section

/-- The gcd of an arbitrary collection, including the empty collection.
Take the least positive common multiple of the common divisors, when one
exists. Replacing it by its gcd with any member proves it divides that member. -/
theorem gcd_exists (s : Set ℕ) : ∃ n : ℕ, ∀ d : ℕ, d ∣ n ↔ ∀ k ∈ s, d ∣ k := by
  classical
  let P (n : ℕ) := ∀ d : ℕ, (∀ k ∈ s, d ∣ k) → d ∣ n
  by_cases h : ∃ n, 0 < n ∧ P n
  · let n := Nat.find h
    obtain ⟨hn, hp⟩ : 0 < n ∧ P n := Nat.find_spec h
    refine ⟨n, fun d => ⟨fun hd k hk => ?_, hp d⟩⟩
    have hm : 0 < n.gcd k := Nat.gcd_pos_of_pos_left _ hn
    have he : n ≤ n.gcd k := Nat.find_min' h ⟨hm,
      fun a ha => Nat.dvd_gcd (hp a ha) (ha k hk)⟩
    have eq : n = n.gcd k := le_antisymm he (Nat.le_of_dvd hn (Nat.gcd_dvd_left n k))
    exact hd.trans (eq.symm ▸ Nat.gcd_dvd_right n k)
  · refine ⟨0, fun d => ⟨fun _ k hk => ?_, fun _ => dvd_zero d⟩⟩
    by_cases he : k = 0
    · rw [he]; exact dvd_zero d
    exact (h ⟨k, Nat.pos_of_ne_zero he, fun _ ha => ha k hk⟩).elim

def gcd (s : Set ℕ) := (gcd_exists s).choose

theorem pow_gcd {G : Type u} [Group G] (s : Set ℕ) (x : G) :
    x ^ gcd s = 1 ↔ ∀ k ∈ s, x ^ k = 1 := by
  simp only [← orderOf_dvd_iff_pow_eq_one]
  exact (gcd_exists s).choose_spec _

def rel (e : GroupWord × GroupWord) : GroupWord := .mul e.1 (.inv e.2)

def powers (E : Set (GroupWord × GroupWord)) : Set ℕ :=
  {k | ∃ e ∈ E, ∃ i, k = ((rel e).power i).natAbs}

def commPowers (E : Set (GroupWord × GroupWord)) : Set ℕ :=
  {k | ∃ e ∈ E, ∃ i j, i ≠ j ∧ k = ((rel e).pairs i j).natAbs}

def m (E : Set (GroupWord × GroupWord)) := gcd (powers E)
def n (E : Set (GroupWord × GroupWord)) :=
  Nat.gcd (gcd (commPowers E)) ((m E).gcd ((m E).choose 2))

variable (E : Set (GroupWord × GroupWord))

theorem n_dvd_m : n E ∣ m E :=
  (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)

theorem n_dvd_choose : n E ∣ (m E).choose 2 :=
  (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)

theorem n_of_unbounded (hm : m E = 0) : n E = gcd (commPowers E) := by
  simp [n, hm]

variable {G : Type u} [Group G]

theorem rel_iff (e : GroupWord × GroupWord) (v : ℕ → G) :
    (rel e).eval v = 1 ↔ e.1.eval v = e.2.eval v := by
  rw [rel, GroupWord.eval, GroupWord.eval, mul_inv_eq_one]

theorem raw_iff (hc : ClassTwo G) :
    GroupModels E G ↔ ExponentDivides (m E) G ∧ ∀ x y : G, ⁅x, y⁆ ^ gcd (commPowers E) = 1 := by
  constructor
  · intro h
    have ht (e) (he : e ∈ E) := ((rel e).tests hc).mp (fun v => (rel_iff e v).mpr (h e he v))
    constructor
    · intro x
      apply (pow_gcd (powers E) x).mpr
      rintro _ ⟨e, he, i, rfl⟩
      exact pow_natAbs_eq_one.mpr ((ht e he).1 i x)
    · intro x y
      apply (pow_gcd _ _).mpr
      rintro _ ⟨e, he, i, j, hij, rfl⟩
      exact pow_natAbs_eq_one.mpr ((ht e he).2 i j hij x y)
  · rintro ⟨hp,hq⟩ e he v
    apply (rel_iff e v).mp
    refine ((rel e).tests hc).mpr ⟨?_, ?_⟩ v
    · intro i x
      exact pow_natAbs_eq_one.mp ((pow_gcd (powers E) x).mp (hp x) _ ⟨e, he, i, rfl⟩)
    · intro i j hij x y
      exact pow_natAbs_eq_one.mp
        ((pow_gcd _ _).mp (hq x y) _ ⟨e, he, i, j, hij, rfl⟩)

/-- The two laws after the class-two power formula. The numbers are
computed solely from the identity set and are independent of the model. -/
theorem pair_iff (hc : ClassTwo G) :
    GroupModels E G ↔ ExponentDivides (m E) G ∧ ∀ x y : G, ⁅x, y⁆ ^ n E = 1 := by
  rw [raw_iff E hc]
  refine and_congr_right fun hp => ⟨fun h x y => ?_, fun h x y => ?_⟩
  · have h' := derived_exponent_of_group_exponent hc hp (commutatorUnit x y)
    have he : ⁅x,y⁆ ^ Nat.gcd (m E) ((m E).choose 2) = 1 := congrArg Subtype.val h'
    exact orderOf_dvd_iff_pow_eq_one.mp
      (Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one (h x y)) (orderOf_dvd_of_pow_eq_one he))
  · exact orderOf_dvd_iff_pow_eq_one.mp
      ((orderOf_dvd_of_pow_eq_one (h x y)).trans (Nat.gcd_dvd_left _ _))

/-- In class two an exponent law on pair commutators holds on the entire
derived subgroup. -/
theorem derived_iff (hc : ClassTwo G) (k : ℕ) :
    ExponentDivides k (commutator G) ↔ ∀ x y : G, ⁅x, y⁆ ^ k = 1 := by
  refine ⟨fun h x y => congrArg Subtype.val (h (commutatorUnit x y)), ?_⟩
  intro h z
  apply Subtype.ext
  have hz : z.val ∈ Subgroup.closure (commutatorSet G) := commutator_eq_closure G ▸ z.property
  change z.val ^ k = 1
  generalize z.val = w at hz ⊢
  induction hz using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨x,y,rfl⟩ := mem_commutatorSet_iff.mp hx
    exact h x y
  | one => exact one_pow _
  | mul x y _ hy hx' hy' =>
    have hcent := hc.commutator_in_center (commutator_eq_closure G |>.symm ▸ hy)
    have hxy : Commute x y := Subgroup.mem_center_iff.mp hcent x
    rw [hxy.mul_pow, hx', hy', one_mul]
  | inv x _ hx => rw [inv_pow, hx, inv_one]

theorem models_iff (hc : ClassTwo G) :
    GroupModels E G ↔ ExponentDivides (m E) G ∧ ExponentDivides (n E) (commutator G) := by
  rw [derived_iff hc]
  exact pair_iff E hc

/-- The exact normal form of a class-two variety. -/
theorem variety_iff (law : ∀ (A : Type u) [Group A], GroupModels E A →
    ∀ x y z : A, ⁅⁅x, y⁆, z⁆ = 1) :
    GroupModels E G ↔ ClassTwo G ∧ ExponentDivides (m E) G ∧
      ExponentDivides (n E) (commutator G) := by
  constructor
  · intro h
    have hc : ClassTwo G := fun z x y =>
      (commutatorElement_eq_one_iff_commute.mp (law G h x y z)).symm
    exact ⟨hc, (models_iff E hc).mp h⟩
  · rintro ⟨hc, hp⟩
    exact (models_iff E hc).mpr hp

#print axioms n_dvd_m
#print axioms n_dvd_choose
#print axioms n_of_unbounded
#print axioms pair_iff
#print axioms models_iff
#print axioms variety_iff
end
end IU.Root.Ch17.JointGroups.Boundary.GroupLaws
