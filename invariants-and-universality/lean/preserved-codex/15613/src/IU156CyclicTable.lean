module
public import IU156RingLayer
public import IU156SemigroupPositive
public import JointGroupsArbitraryCyclicStagesExact

/-! Theorem 15.6.1, p. 298. A common table for the sums of cyclics used at
all stages of the integral construction when the unary modulus is zero. -/
@[expose] public section
open scoped Cardinal DirectSum Classical
open IU.Root.Packing
universe u
namespace IU.Root.Ch17.JointGroups.Boundary.Integral
open SemigroupTests (Label square_labels)
noncomputable section

variable {D I : Type u} [AddCommGroup D] (E : Set (RingWord × RingWord))

def formTests {B : Type u} [AddCommGroup B] (F : B →+ B →+ D) : Prop :=
  (∀ p ∈ pairs E, ∀ x y, p.1 • F x y + p.2 • F y x = 0) ∧
  (∀ p ∈ unary E, ∀ x, p.2 • F x x = 0)

section Table
variable (n : I → ℕ) (r : I → I → D)

def admissible (i j : I) : Prop :=
  ((n i : ℤ) • r i j = 0 ∧ (n j : ℤ) • r i j = 0) ∧
  (∀ p ∈ pairs E, p.1 • r i j + p.2 • r j i = 0) ∧
  (i = j → ∀ p ∈ unary E, p.2 • r i i = 0)

def repaired (i j : I) : D :=
  if admissible E n r i j ∧ admissible E n r j i then r i j else 0

def table [DecidableEq I] : (⨁ i, IntCyclic (n i)) →+ (⨁ i, IntCyclic (n i)) →+ D :=
  formsOnCyclicSums n n (repaired E n r)

abbrev gen [DecidableEq I] (i : I) := DirectSum.of (fun i => IntCyclic (n i)) i (intCyclicOne (n i))

variable [DecidableEq I]

theorem gen_killed (i : I) : (n i : ℤ) • gen n i = 0 := by
  rw [gen, ← map_zsmul, intCyclicOne_annihilated, map_zero]

theorem table_gen (i j : I) : table E n r (gen n i) (gen n j) = repaired E n r i j := by
  rw [table,gen,gen,formsOnCyclicSums_generator]
  unfold clippedValue
  apply ite_eq_left
  unfold repaired
  split
  · next h => exact h.1.1
  · exact ⟨smul_zero _,smul_zero _⟩

theorem table_pair (p : ℤ × ℤ) (hp : p ∈ pairs E) (x y : ⨁ i, IntCyclic (n i)) :
    p.1 • table E n r x y + p.2 • table E n r y x = 0 := by
  let F := table E n r
  have h : p.1 • F + p.2 • F.flip = 0 := by
    apply cyclicSums_form_ext n n
    intro i j
    change p.1 • table E n r (gen n i) (gen n j) + p.2 • table E n r (gen n j) (gen n i) = 0
    rw [table_gen, table_gen]
    by_cases h : admissible E n r i j ∧ admissible E n r j i
    · simpa only [repaired, ite_eq_left h, ite_eq_left h.symm] using h.1.2.1 p hp
    · have h' : ¬ (admissible E n r j i ∧ admissible E n r i j) := fun hf => h hf.symm
      simp only [repaired, ite_eq_right h, ite_eq_right h', smul_zero, add_zero]
  exact DFunLike.congr_fun (DFunLike.congr_fun h x) y

theorem table_diag (p : ℤ × ℤ) (hp : p ∈ unary E) (x : ⨁ i, IntCyclic (n i)) :
    p.2 • table E n r x x = 0 := by
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero, smul_zero]
  | add x y hx hy =>
    simp only [map_add, AddMonoidHom.add_apply, smul_add, hx, hy, zero_add, add_zero]
    exact table_pair E n r (p.2,p.2) (polarization_mem hp) y x
  | of i a =>
    have hh : p.2 • table E n r (gen n i) (gen n i) = 0 := by
      rw [table_gen]
      unfold repaired
      split
      · next h => exact h.1.2.2 rfl p hp
      · exact smul_zero _
    obtain ⟨k,rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (n i : ℤ)) a
    have he : (QuotientAddGroup.mk' (AddSubgroup.zmultiples (n i : ℤ))) k =
        k • intCyclicOne (n i) := intCyclicCoe_as_zsmul k
    rw [he,map_zsmul]
    change p.2 • table E n r (k • gen n i) (k • gen n i) = 0
    rw [map_zsmul,map_zsmul,AddMonoidHom.zsmul_apply,smul_comm p.2 k,
      smul_comm p.2 k,hh,smul_zero,smul_zero]
end Table

variable {c : Cardinal.{u}}

/-- Tagged labels carry the order of a cyclic generator, allowing order
zero for an infinite cyclic group. -/
abbrev Code (c : Cardinal.{u}) := Label c × ℕ

abbrev Axis (c : Cardinal.{u}) := ⨁ j : Code c, IntCyclic j.2

theorem axis_card (hc : ℵ₀ ≤ c) : Cardinal.mk (Axis c) ≤ c := by
  have hs : Cardinal.mk (Slot c) ≤ c := (Cardinal.mk_ord_toType c).le
  apply cyclicSum_card_le Prod.snd hc
  rw [Cardinal.mk_prod,Cardinal.lift_uzero,Cardinal.mk_nat,Cardinal.lift_aleph0]
  exact (mul_le_mul' (slot_card_pair hc hs (slot_card_pair hc hs hs)) hc).trans_eq
    (Cardinal.mul_eq_self hc)

theorem table_match [DecidableEq I] (r : Code c → Code c → D) (n : I → ℕ)
    (t : (⨁ i, IntCyclic (n i)) →+ (⨁ i, IntCyclic (n i)) →+ D)
    (ht : formTests E t) (e : I ↪ Code c) (hn : ∀ i, n i = (e i).2)
    (he : ∀ i j, r (e i) (e j) = t (gen n i) (gen n j)) :
    ∃ g : (⨁ i, IntCyclic (n i)) →+ Axis c, Function.Injective g ∧
      ∀ x y, table E Prod.snd r (g x) (g y) = t x y := by
  have ha (i j : I) : admissible E Prod.snd r (e i) (e j) := by
    unfold admissible
    rw [← hn, ← hn, he, he, he]
    refine ⟨⟨?_,?_⟩,fun p hp => ht.1 p hp _ _,fun _ p hp => ht.2 p hp _⟩
    · rw [← AddMonoidHom.zsmul_apply, ← map_zsmul, gen_killed, map_zero]
      rfl
    · rw [← map_zsmul, gen_killed, map_zero]
  let g := cyclicReindex (m := Prod.snd) e hn
  refine ⟨g,cyclicReindex_injective _ _,?_⟩
  have hh : formPullback g g (table E Prod.snd r) = t := by
    apply cyclicSums_form_ext n n
    intro i j
    change table E Prod.snd r (g (gen n i)) (g (gen n j)) = t (gen n i) (gen n j)
    have hg (i : I) : g (gen n i) = gen Prod.snd (e i) := cyclicReindex_one e hn i
    rw [hg,hg,table_gen,repaired,ite_eq_left (And.intro (ha i j) (ha j i)),he]
  exact fun x y => DFunLike.congr_fun (DFunLike.congr_fun hh x) y

#print axioms table_pair
#print axioms table_diag
#print axioms table_match
end
end IU.Root.Ch17.JointGroups.Boundary.Integral
