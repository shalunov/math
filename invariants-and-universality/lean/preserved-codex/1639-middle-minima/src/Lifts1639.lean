import Projected1639

/-! Lift a local cyclic coordinate, with the correct central power on the entire section. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups IU.Root.Ch17.JointGroups.Boundary
open scoped commutatorElement
open EastonBV EastonBV.Name IU1632
namespace IU1639.NamedGroup.Middle
universe u
variable {κ : Cardinal.{u}} {B : Type u} [CompleteBooleanAlgebra B] {p q r : B}
variable {C : Type u} [CommGroup C] {G H : Type u} [Group G] [Group H]
    {m n : ℕ}
variable {T : Canvas κ B C} {K : Fiber κ B} {hg : ClassTwo K.Point}
  {U : Projection T K.congruence hg} {a : SmallDivisible κ} {x y : K.Point}
namespace Projection

theorem at_zero (h : U.value p x 0) (z : K.Point) : p ≤ K.congruence.eq ⁅x,z⁆ 1 := by
  change p ≤ T.D.eq (U.π x) (T.ct 1) at h
  rw [map_one,← U.π.map_one,U.test] at h
  have e := h.trans (iInf_le _ z)
  rw [commutatorElement_eq_one_iff_mul_comm.mpr ((one_mul z).trans (mul_one z).symm)] at e
  exact e

theorem zero_center (h : U.value ⊤ x 0) : x ∈ Subgroup.center K.Point :=
  Subgroup.mem_center_iff.mpr fun z =>
    (commutatorElement_eq_one_iff_mul_comm.mp ((K.eq_iff _ _).mp
      (le_top.trans (at_zero h z)))).symm

theorem cut_value (h : U.value p x a) : ∃ y, U.value p y a ∧ U.value pᶜ y 0 := by
  obtain ⟨y,hy,h₀⟩ := cut K p x
  exact ⟨y,h.change hy,(U.center 1).change h₀⟩

theorem local_center (h : U.value p x 0) : ∃ z : Subgroup.center K.Point,
    p ≤ K.congruence.eq x z.val := by
  obtain ⟨y,hy,h₀⟩ := cut K p x
  exact ⟨⟨y,zero_center (U := U) (merge (h.change hy) ((U.center 1).change h₀))⟩,flipEq hy⟩

theorem degree (hb : Bounds m n K.Point) (hp : ⊥ < p) (h : U.value p x a) :
    addOrderOf a ∣ n := by
  have hc : x^n ∈ Subgroup.center K.Point := by
    apply Subgroup.mem_center_iff.mpr
    intro z
    apply commutatorElement_eq_one_iff_mul_comm.mp
    exact (map_pow (rightComm hb.two z) x n).trans (hb.derived z x)
  exact addOrderOf_dvd_of_nsmul_eq_zero ((h.pow n).unique (U.center ⟨_,hc⟩) hp)

structure Basis (U : Projection T K.congruence hg) (n l : ℕ) where
  S : Set (B × SmallDivisible κ)
  hi : Indep S
  total : Total (level U.chart l.factorial) S
  g : S → K.Point
  val : ∀ i : S, U.value i.val.1 (g i) i.val.2
  central : ∀ i : S, (g i) ^ addOrderOf i.val.2 ∈ Subgroup.center K.Point
  divides : ∀ i : S, addOrderOf i.val.2 ∣ n

theorem basis (U : Projection T K.congruence hg) (hb : Bounds m n K.Point) (l : ℕ) :
    Nonempty (Basis U n l) := by
  obtain ⟨S,hl,hi,ht⟩ := coordinates U.anti l.factorial (Nat.factorial_pos _)
  have h (i : S) : ∃ y, U.value i.val.1 y i.val.2 ∧ U.value i.val.1ᶜ y 0 := by
    obtain ⟨_,h⟩ := (level_mem.mp (hl _ i.property).2).1
    exact cut_value h
  choose g hv hz using h
  refine ⟨S,hi,ht,g,hv,fun i => ?_,fun i => degree hb (hl _ i.property).1 (hv i)⟩
  have ha := (hv i).pow (addOrderOf i.val.2)
  have he := (hz i).pow (addOrderOf i.val.2)
  rw [addOrderOf_nsmul_eq_zero] at ha
  rw [smul_zero] at he
  exact zero_center (U := U) (merge ha he)

end Projection

end IU1639.NamedGroup.Middle
