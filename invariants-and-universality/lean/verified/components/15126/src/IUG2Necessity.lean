module
public import IUGroupBase
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.ResiduallyFinite
public import Mathlib.GroupTheory.Sylow

/-!
## Abelian Sylows are necessary for residual finiteness of a variety

For any model, identify the centres of its countably many copies in a quotient
of the power. Each centre still embeds. Pigeonhole in a finite quotient shows
that any commutator which is central must be trivial. In a finite p-group this
forces commutativity by taking the centre modulo the centre.
-/

@[expose] public section

open scoped commutatorElement IsMulCommutative
open Subgroup
universe u
namespace IU.Root.Ch17.JointGroups.Boundary
namespace SylowNecessity

/-- The central relations have finite support and total product one.
Equivalently, every sufficiently long initial product is one. -/
private def relations (A : Type u) [CommGroup A] : Subgroup (ℕ → A) where
  carrier := {f | ∃ n : ℕ, ∀ m > n, ∏ k ∈ Finset.range m, f k = 1}
  one_mem' := ⟨0, by simp⟩
  mul_mem' := by
    rintro f g ⟨i, hi⟩ ⟨j, hj⟩
    refine ⟨max i j, fun m hm => ?_⟩
    simp only [Pi.mul_apply, Finset.prod_mul_distrib, hi m (lt_of_le_of_lt (le_max_left _ _) hm),
      hj m (lt_of_le_of_lt (le_max_right _ _) hm), one_mul]
  inv_mem' := by
    rintro f ⟨i, hi⟩
    refine ⟨i, fun m hm => ?_⟩
    simp only [Pi.inv_apply, Finset.prod_inv_distrib, hi m hm, inv_one]

private def copy {A : Type u} [Group A] (i : ℕ) : A →* ℕ → A :=
  MonoidHom.mulSingle (fun _ : ℕ => A) i

private theorem copy_balance {A : Type u} [CommGroup A] (a : A) (i j : ℕ) :
    (copy i a)⁻¹ * copy j a ∈ relations A := by
  refine ⟨max i j, fun m hm => ?_⟩
  have hi : i < m := lt_of_le_of_lt (le_max_left _ _) hm
  have hj : j < m := lt_of_le_of_lt (le_max_right _ _) hm
  simp [copy, Finset.prod_mul_distrib, Finset.prod_inv_distrib, hi, hj]

private theorem copy_faithful {A : Type u} [CommGroup A] (a : A)
    (ha : copy 0 a ∈ relations A) : a = 1 := by
  obtain ⟨n, hn⟩ := ha
  simpa [copy] using hn (n + 1) (Nat.lt_succ_self _)

variable {G : Type u} [Group G]

private theorem include_copy (z : center G) (i : ℕ) :
    (center G).subtype.compLeft ℕ (copy i z) = copy i (z : G) := by
  funext j
  change ((copy i z j : center G) : G) = copy i (z : G) j
  by_cases h : j = i <;> simp [copy, h]

/-- In a residually finite quotient, a commutator common to every copy
vanishes, since generators from different copies commute. -/
private theorem common_commutator {Q : Type u} [Group Q] [Group.ResiduallyFinite Q]
    (q : (ℕ → G) →* Q) (x y : G)
    (common : ∀ i : ℕ, q (copy 0 ⁅x, y⁆) = q (copy i ⁅x, y⁆)) :
    q (copy 0 ⁅x, y⁆) = 1 := by
  by_contra hne
  obtain ⟨K, hK⟩ := Group.exists_finiteIndexNormalSubgroup_notMem _ hne
  let f := (QuotientGroup.mk' K.toSubgroup).comp q
  obtain ⟨i, j, hij, h⟩ := Finite.exists_ne_map_eq_of_infinite (fun i => f (copy i x))
  have commute : Commute (copy j x) (copy i y) :=
    Pi.mulSingle_commute (f := fun _ : ℕ => G) hij.symm x y
  apply hK
  rw [common i]
  apply (QuotientGroup.eq_one_iff (N := K.toSubgroup) _).mp
  change f (copy i ⁅x, y⁆) = 1
  rw [map_commutatorElement, map_commutatorElement, h]
  exact (commute.map f).commutator_eq

variable {E : Set (GroupWord × GroupWord)}

/-- The central quotient identifies all copies of the centre faithfully. -/
theorem central_commutator_eq_one (h : AllRF.{u} E) (hG : GroupModels E G)
    (x y : G) (hz : ⁅x, y⁆ ∈ center G) : ⁅x, y⁆ = 1 := by
  let z : center G := ⟨⁅x, y⁆, hz⟩
  let c := (center G).subtype.compLeft ℕ
  let N := (relations (center G)).map c
  have : N.Normal := by
    apply normal_of_le_center
    rintro _ ⟨f, _, rfl⟩
    exact mem_center_iff.mpr fun g => funext fun i => mem_center_iff.mp (f i).property (g i)
  let q := QuotientGroup.mk' N
  have hp : GroupModels E (ℕ → G) := GroupModels.pi (fun _ => hG)
  have : Group.ResiduallyFinite ((ℕ → G) ⧸ N) :=
    h _ (hp.of_surjective q (QuotientGroup.mk'_surjective N))
  have heq : ∀ i : ℕ, q (copy 0 ⁅x, y⁆) = q (copy i ⁅x, y⁆) := by
    intro i
    apply QuotientGroup.eq.mpr
    refine ⟨_, copy_balance z 0 i, ?_⟩
    rw [map_mul, map_inv, show c (copy 0 z) = copy 0 ⁅x, y⁆ from include_copy z 0,
      show c (copy i z) = copy i ⁅x, y⁆ from include_copy z i]
  have hz0 : copy 0 ⁅x, y⁆ ∈ N :=
    (QuotientGroup.eq_one_iff _).mp (common_commutator q x y heq)
  obtain ⟨f, hf, hcf⟩ := hz0
  have hfc : f = copy 0 z := by
    have hc : c f = c (copy 0 z) := hcf.trans (include_copy z 0).symm
    exact funext fun i => Subtype.ext (congrFun hc i)
  exact congrArg Subtype.val (copy_faithful z (hfc ▸ hf))

/-- A central element modulo the centre lifts to an element whose commutators
are all central. Thus the quotient has trivial centre and, being a finite
p-group, is itself trivial. -/
theorem pgroup_commutes (h : AllRF.{u} E) (hG : GroupModels E G)
    [Finite G] {p : ℕ} [Fact p.Prime] (hp : IsPGroup p G) (x y : G) :
    x * y = y * x := by
  let q := QuotientGroup.mk' (center G)
  have ht : Subsingleton (G ⧸ center G) := by
    by_contra hn
    have := not_subsingleton_iff_nontrivial.mp hn
    have := (hp.to_quotient (center G)).center_nontrivial
    obtain ⟨z, hz⟩ := exists_ne (1 : center (G ⧸ center G))
    obtain ⟨a, ha⟩ := QuotientGroup.mk'_surjective (center G) z.val
    apply hz
    apply Subtype.ext
    rw [← ha, Subgroup.coe_one, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    apply mem_center_iff.mpr
    intro b
    apply commutatorElement_eq_one_iff_mul_comm.mp
    apply central_commutator_eq_one h hG
    apply (QuotientGroup.eq_one_iff _).mp
    change q ⁅b, a⁆ = 1
    rw [map_commutatorElement, show q a = z.val from ha, commutatorElement_eq_one_iff_mul_comm]
    exact mem_center_iff.mp z.property (q b)
  exact mem_center_iff.mp ((QuotientGroup.eq_one_iff y).mp (ht.elim _ _)) x

end SylowNecessity

/-- Necessity also holds for each finite member of an arbitrary variety. -/
theorem allRF_sylow {E : Set (GroupWord × GroupWord)} (h : AllRF.{u} E)
    (F : Type u) [Group F] [Finite F] (hF : GroupModels E F) : SylowAbelian F := by
  intro p hp P x y
  exact SylowNecessity.pgroup_commutes h
    (hF.of_injective P.toSubgroup.subtype P.toSubgroup.subtype_injective) P.isPGroup' x y

end IU.Root.Ch17.JointGroups.Boundary
