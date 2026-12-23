module
public import JointGroupsWreathCardinalityExact
public import Mathlib.Tactic.Ring

@[expose] public section
open scoped Classical Cardinal commutatorElement
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

def wreathDelta (Q : Type u) [Group Q] (y : Q) : ℤ := if y = 1 then 1 else 0

def wreathDifference {Q : Type u} [Group Q] (q : Q) (p : Q → ℤ) (y : Q) : ℤ :=
  p y - p (y*q)

def wreathIntegralBase {Q : Type u} [Group Q] (p : Q → ℤ) : RightWreath (Multiplicative ℤ) Q :=
  RightWreath.intoBase (fun y => Multiplicative.ofAdd (p y))

theorem wreathIntegralBase_commutator {Q : Type u} [Group Q] (p : Q → ℤ)
    (x : RightWreath (Multiplicative ℤ) Q) :
    ⁅wreathIntegralBase p,x⁆ = wreathIntegralBase (wreathDifference x.top p) := by
  apply RightWreath.ext
  · funext y
    simp only [commutatorElement_def,RightWreath.mul_base,
      RightWreath.inv_base,RightWreath.inv_top,wreathIntegralBase,RightWreath.intoBase,
      MonoidHom.coe_mk,OneHom.coe_mk,inv_one,mul_one,mul_assoc,mul_inv_cancel]
    change p y + ((x.base y).toAdd + (-(p (y*x.top)) + -(x.base y).toAdd)) =
      p y - p (y*x.top)
    ring
  · simp [commutatorElement_def,wreathIntegralBase,RightWreath.intoBase]

theorem wreathDifference_cube {Q : Type u} [Group Q] (q : Q) (p : Q → ℤ) (y : Q) :
    wreathDifference q (wreathDifference q (wreathDifference q p)) y =
      p y - 3*p (y*q) + 3*p ((y*q)*q) - p (((y*q)*q)*q) := by
  unfold wreathDifference
  ring

theorem wreathDifference_cube_delta_nonzero {Q : Type u} [Group Q] {q : Q} (hq : q ≠ 1) :
    ∃ y, wreathDifference q (wreathDifference q (wreathDifference q (wreathDelta Q))) y ≠ 0 := by
  by_cases h3 : (q*q)*q = 1
  · have h2 : q*q ≠ 1 := fun h => hq (by simpa [h] using h3)
    refine ⟨q,by rw [wreathDifference_cube,h3,one_mul]; simp [wreathDelta,hq,h2]⟩
  · refine ⟨1,?_⟩
    rw [wreathDifference_cube,one_mul]
    by_cases h2 : q*q = 1 <;> simp [wreathDelta,hq,h2,h3]

abbrev WreathQuotientWitness (Q : Type u) [Group Q] :=
  Subgroup.closure (Set.range (RightWreath.intoTop (A:=Multiplicative ℤ) (Q:=Q)) ∪
    {wreathIntegralBase (wreathDelta Q)})

def wreathWitnessTop {Q : Type u} [Group Q] : Q →* WreathQuotientWitness Q :=
  RightWreath.intoTop.codRestrict _ (fun q => Subgroup.subset_closure (Or.inl ⟨q,rfl⟩))

def wreathWitnessProjection {Q : Type u} [Group Q] : WreathQuotientWitness Q →* Q :=
  RightWreath.project.comp (WreathQuotientWitness Q).subtype

theorem wreathWitnessProjection_onTop {Q : Type u} [Group Q] (q : Q) :
    wreathWitnessProjection (wreathWitnessTop q) = q := rfl

theorem wreathWitnessProjection_surj {Q : Type u} [Group Q] :
    Function.Surjective (@wreathWitnessProjection Q _) :=
  fun q => ⟨wreathWitnessTop q,wreathWitnessProjection_onTop q⟩

theorem wreathWitnessProjection_classTwo {Q : Type u} [Group Q] :
    ClassTwo (@wreathWitnessProjection Q _).ker := by
  let f : (wreathWitnessProjection (Q:=Q)).ker →* (RightWreath.project (A:=Multiplicative ℤ) (Q:=Q)).ker :=
    ((WreathQuotientWitness Q).subtype.comp (wreathWitnessProjection (Q:=Q)).ker.subtype).codRestrict _
      (fun x => x.property)
  have hf : Function.Injective f := fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : (RightWreath.project (A:=Multiplicative ℤ) (Q:=Q)).ker => z.val) h))
  apply classTwo_of_embedding f hf
  intro x y z
  have hTop (a : (RightWreath.project (A:=Multiplicative ℤ) (Q:=Q)).ker) : a.val.top = 1 :=
    MonoidHom.mem_ker.mp a.property
  have comm (a b : (RightWreath.project (A:=Multiplicative ℤ) (Q:=Q)).ker) : Commute a b := by
    apply Subtype.ext
    apply RightWreath.ext
    · funext t
      simp only [Subgroup.coe_mul,RightWreath.mul_base,hTop,mul_one]
      exact mul_comm (a.val.base t) (b.val.base t)
    · simp only [Subgroup.coe_mul,RightWreath.mul_top,hTop]
  exact comm x ⁅y,z⁆

theorem wreath_witness_card {Q : Type u} [Group Q] {θ : Cardinal.{u}}
    (hθ : ℵ₀ ≤ θ) (hQ : Cardinal.mk Q ≤ θ) : Cardinal.mk (WreathQuotientWitness Q) ≤ θ := by
  apply subgroup_closure_card_le hθ
  refine (Cardinal.mk_union_le _ _).trans ?_
  rw [Cardinal.mk_singleton]
  exact (add_le_add (Cardinal.mk_range_le.trans hQ) (Cardinal.one_le_aleph0.trans hθ)).trans_eq
    (Cardinal.add_eq_self hθ)

theorem wreathWitness_no_kernel_away {Q R : Type u} [Group Q] [Group R]
    (π : WreathQuotientWitness Q →* R) (hc : ClassTwo π.ker) (x : WreathQuotientWitness Q)
    (hx : π x = 1) : wreathWitnessProjection x = 1 := by
  by_contra hn
  let d : WreathQuotientWitness Q := ⟨wreathIntegralBase (wreathDelta Q),
    Subgroup.subset_closure (Or.inr (Set.mem_singleton _))⟩
  have h₁ : π ⁅d,x⁆ = 1 := by rw [map_commutatorElement,hx,commutatorElement_one_right]
  let a : π.ker := ⟨⁅d,x⁆,MonoidHom.mem_ker.mpr h₁⟩
  let z : π.ker := ⟨x,MonoidHom.mem_ker.mpr hx⟩
  have hc' : ⁅⁅a,z⁆,z⁆ = 1 := commutatorElement_eq_one_iff_mul_comm.mpr (hc z a z).eq.symm
  let f := (WreathQuotientWitness Q).subtype.comp π.ker.subtype
  have h := congrArg f hc'
  simp only [map_commutatorElement,map_one] at h
  change ⁅⁅⁅wreathIntegralBase (wreathDelta Q),x.val⁆,x.val⁆,x.val⁆ = 1 at h
  rw [wreathIntegralBase_commutator,wreathIntegralBase_commutator,wreathIntegralBase_commutator] at h
  obtain ⟨y,hy⟩ := wreathDifference_cube_delta_nonzero hn
  exact hy (congrArg (fun z : RightWreath (Multiplicative ℤ) Q => (z.base y).toAdd) h)

theorem wreathWitness_top_detected {Q R : Type u} [Group Q] [Group R]
    (π : WreathQuotientWitness Q →* R) (hc : ClassTwo π.ker) :
    Function.Injective (π.comp (wreathWitnessTop (Q:=Q))) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply le_antisymm _ bot_le
  intro q hq
  exact Subgroup.mem_bot.mpr (wreathWitness_no_kernel_away π hc _ (MonoidHom.mem_ker.mp hq))

#print axioms wreathWitness_top_detected
end
end IU.Root.Ch17.JointGroups
