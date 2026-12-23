module
public import JointGroupsInterpolationWithoutClosureExact
public import Mathlib.SetTheory.Cardinal.Continuum

@[expose] public section
open scoped Cardinal Classical
universe u
namespace IU.Root.Ch17.JointGroups
open IU.Root.Packing
noncomputable section

theorem singleton_subsets_cover_forces_product {X : Type u} {a b q : Cardinal.{u}} (ha : 1 ≤ a)
    (h : CofinalAt (fun (S : SmallSubset X a) (T : SmallSubset X b) => S.val ⊆ T.val) q) :
    Cardinal.mk X ≤ q*b := by
  obtain ⟨F,hF,h⟩ := h
  have hx (x : X) : ∃ T : F, x ∈ T.val.val := by
    obtain ⟨T,hT,hx⟩ := h ⟨{x},(Cardinal.mk_singleton x).trans_le ha⟩
    exact ⟨⟨T,hT⟩,hx (Set.mem_singleton x)⟩
  choose f hf using hx
  let e (x : X) : F × Slot b :=
    (f x,toOrdinalSlots (f x).val.property ⟨x,hf x⟩)
  have hE : Function.Injective e := by
    intro x y h
    have hs : f x = f y := congrArg Prod.fst h
    have hd := congrArg Prod.snd h
    change toOrdinalSlots (f x).val.property ⟨x,hf x⟩ =
      toOrdinalSlots (f y).val.property ⟨y,hf y⟩ at hd
    have aux {A B : F} (he : A = B) (z : A.val.val) (w : B.val.val)
        (hh : toOrdinalSlots A.val.property z = toOrdinalSlots B.val.property w) :
        z.val = w.val := by
      subst B
      exact congrArg Subtype.val ((toOrdinalSlots A.val.property).injective hh)
    exact aux hs ⟨x,hf x⟩ ⟨y,hf y⟩ hd
  refine (Cardinal.mk_le_of_injective hE).trans ?_
  rw [Cardinal.mk_prod,Cardinal.lift_id,Cardinal.lift_id,Cardinal.mk_ord_toType]
  exact mul_le_mul' hF le_rfl

theorem real_subset_floor_ge_continuum {a b : Cardinal.{u}} (ha : ℵ₀ ≤ a) (hab : a ≤ b)
    (hb : b < (2 : Cardinal.{u}) ^ ℵ₀) :
    (2 : Cardinal.{u}) ^ ℵ₀ ≤ SubsetNumber RealAlphabet.{u} a b := by
  let C := (2 : Cardinal.{u}) ^ ℵ₀
  let S := {q | CofinalAt (fun (A : SmallSubset RealAlphabet.{u} a) (B : SmallSubset RealAlphabet.{u} b) =>
    A.val ⊆ B.val) q}
  have h₀ : S.Nonempty := by
    refine ⟨Cardinal.mk (SmallSubset RealAlphabet.{u} b),Set.univ,Cardinal.mk_univ.le,fun A => ?_⟩
    exact ⟨⟨A.val,A.property.trans hab⟩,Set.mem_univ _,Set.Subset.rfl⟩
  have hh := singleton_subsets_cover_forces_product (X:=RealAlphabet.{u})
    (Cardinal.one_le_aleph0.trans ha) (csInf_mem h₀)
  rw [mk_real_alphabet] at hh
  by_contra h
  exact (not_lt_of_ge hh) (Cardinal.mul_lt_of_lt ((Cardinal.cantor _).le) (lt_of_not_ge h) hb)

theorem continuum_lower_for_integral_tensors {r : ℕ} (hr : 2 ≤ r) {a b : Cardinal.{u}}
    (ha : ℵ₀ ≤ a) (hab : a ≤ b) (hb : b < (2 : Cardinal.{u}) ^ ℵ₀) :
    (2 : Cardinal.{u}) ^ ℵ₀ ≤ MultiTensorNumber r a b :=
  (real_subset_floor_ge_continuum ha hab hb).trans
    ((le_max_right _ _).trans (tensor_interpolation_individual hr ha hab).1.1)

def optionSequenceSubset {X : Type u} (F : Slot (ℵ₀ : Cardinal.{u}) → Option X) :
    SmallSubset X ℵ₀ :=
  ⟨Option.some ⁻¹' Set.range F,
    ((Cardinal.mk_preimage_of_injective _ _ (Option.some_injective _)).trans Cardinal.mk_range_le).trans_eq
      (Cardinal.mk_ord_toType ℵ₀)⟩

theorem real_subset_floor_at_countable_le : SubsetNumber RealAlphabet.{u} ℵ₀ ℵ₀ ≤ (2 : Cardinal.{u}) ^ ℵ₀ := by
  apply csInf_le (OrderBot.bddBelow _)
  refine ⟨Set.range optionSequenceSubset,Cardinal.mk_range_le.trans ?_,fun A => ?_⟩
  · rw [Cardinal.mk_arrow,Cardinal.lift_id,Cardinal.lift_id,Cardinal.mk_ord_toType,Cardinal.mk_option,mk_real_alphabet]
    have hc : ℵ₀ ≤ (2 : Cardinal.{u}) ^ ℵ₀ := (Cardinal.cantor _).le
    rw [Cardinal.add_eq_max hc,max_eq_left (Cardinal.one_le_aleph0.trans hc)]
    exact Cardinal.continuum_power_aleph0.le
  · let e := toOrdinalSlots A.property
    let f (n : Slot (ℵ₀ : Cardinal.{u})) : Option RealAlphabet.{u} :=
      if h : ∃ x, e x = n then some h.choose.val else none
    refine ⟨optionSequenceSubset f,⟨f,rfl⟩,fun x hx => ?_⟩
    let y : A.val := ⟨x,hx⟩
    have hf : ∃ t, e t = e y := ⟨y,rfl⟩
    exact ⟨e y, by
      have hh := (e.injective hf.choose_spec)
      simp only [f,dite_eq_left hf,hh,y]⟩

theorem weak_array_floor_at_countable_le (r : ℕ) :
    WeakArrayNumber r (ℵ₀ : Cardinal.{u}) ℵ₀ ≤ 2 ^ ℵ₀ := by
  apply csInf_le (OrderBot.bddBelow _)
  refine ⟨Set.univ,Cardinal.mk_univ.trans_le ?_,fun T => ⟨T,Set.mem_univ _,fun _ => id,Function.Embedding.refl _,fun _ => rfl⟩⟩
  rw [Packing.Array,Cardinal.mk_arrow,Cardinal.lift_id,Cardinal.lift_id,Cardinal.mk_ord_toType]
  exact (Cardinal.power_le_power_left (ne_of_gt Cardinal.aleph0_pos) (slot_card_power le_rfl r)).trans_eq
    Cardinal.aleph0_power_aleph0

theorem integral_tensor_countable_continuum (r : ℕ) (hr : 2 ≤ r) :
    MultiTensorNumber r (ℵ₀ : Cardinal.{u}) ℵ₀ = 2 ^ ℵ₀ := by
  have h₀ : (ℵ₀ : Cardinal.{u}) ^ ℵ₀ = max (ℵ₀ : Cardinal.{u}) (2 ^ ℵ₀) := by
    rw [Cardinal.aleph0_power_aleph0,max_eq_right (Cardinal.cantor _).le]
    rfl
  have hT := (tensor_interpolation_individual hr le_rfl le_rfl).2 h₀
  exact le_antisymm (hT.trans_le (max_le (weak_array_floor_at_countable_le r) real_subset_floor_at_countable_le))
    (continuum_lower_for_integral_tensors hr le_rfl le_rfl (Cardinal.cantor _))

#print axioms continuum_lower_for_integral_tensors
#print axioms integral_tensor_countable_continuum
end
end IU.Root.Ch17.JointGroups
