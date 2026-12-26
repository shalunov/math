import Ambient1645
import JointGroupsSmallDerivedUpperExact

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1645

open Cardinal IU.Root.Ch17.JointGroups
open scoped Classical
universe u

/-- Store an entire row together with its tag, retaining injectivity even for repeated rows. -/
theorem commonBitTable (a : Cardinal.{u}) :
    ∃ b : Cardinal.{u}, a ≤ b ∧ ∃ H : BitTable b, ∀ A : BitTable a, TableReceives A H := by
  let C := a.ord.ToType
  let R := C × (C → ULift.{u} Bool)
  let b := max a (#R)
  have hab : a ≤ b := le_max_left _ _
  let fr : R ↪ b.ord.ToType := toOrdinalSlots (le_max_right _ _)
  let fc : C ↪ b.ord.ToType := toOrdinalSlots ((mk_ord_toType a).le.trans hab)
  let F : R → C → ULift.{u} Bool := fun r c => r.2 c
  let H := tableFrom fr fc F
  let er := Equiv.ofInjective fr fr.injective
  let ec := Equiv.ofInjective fc fc.injective
  refine ⟨b,hab,H,fun A => ?_⟩
  let tag : A.rows → R := fun i => (i.val,fun j =>
    if h : j ∈ A.cols then A.val i ⟨j,h⟩ else ⟨false⟩)
  have hi : Function.Injective tag := fun _ _ he => Subtype.ext (congrArg Prod.fst he)
  refine ⟨⟨fun i => er (tag i),er.injective.comp hi⟩,
    ⟨fun j => ec j.val,ec.injective.comp Subtype.val_injective⟩,fun i j => ?_⟩
  change F (er.symm (er (tag i))) (ec.symm (ec j.val)) = A.val i j
  simp only [Equiv.symm_apply_apply, F, tag, dite_eq_left j.property]

private theorem derived_bound {Y : Type u} [Group Y] {b : Bool} (h : GroundLaw (.small b) Y) :
    #(commutator Y) ≤ 2 := by
  let f : commutator Y → ULift.{u} Bool := fun x => ⟨decide (x.val = 1)⟩
  have hi : Function.Injective f := by
    intro x y he
    have he' : x.val = 1 ↔ y.val = 1 := by
      simpa [f] using congrArg ULift.down he
    apply Subtype.ext
    rcases h.1 x y x.property y.property with hx | hy | hxy
    · exact hx.trans (he'.mp hx).symm
    · exact (he'.mpr hy).trans hy.symm
    · exact hxy
  exact (mk_le_of_injective hi).trans_eq (by simp)

private theorem common_bound {I : Type u} (Y : I → Type u) (i : I) :
    #(Y i) ≤ max ℵ₀ #(Σ j, Y j) := by
  apply le_max_of_le_right
  exact mk_le_of_injective (f := Sigma.mk i) (by intro x y h; simpa using h)

private theorem small_of_bound {X : Type u} [Group X] (hX : #(commutator X) ≤ 2) :
    ∀ x y : X, x ∈ commutator X → y ∈ commutator X → x = 1 ∨ y = 1 ∨ x = y := by
  intro x y hx hy
  by_cases h : x = 1
  · exact Or.inl h
  by_cases h' : y = 1
  · exact Or.inr (Or.inl h')
  have he : (⟨x,hx⟩ : commutator X) = ⟨y,hy⟩ :=
    two_group_nonone_unique hX (fun e => h (congrArg Subtype.val e))
      (fun e => h' (congrArg Subtype.val e))
  exact Or.inr (Or.inr (congrArg Subtype.val he))

/-- A set of groups with derived group of order at most two embeds member by member
in a single such group. The optional exponent-four identity holds throughout. -/
theorem smallAmbient {I : Type u} (Y : I → Type u) [∀ i, Group (Y i)] (b : Bool)
    (h : ∀ i, GroundLaw (.small b) (Y i)) :
    ∃ (X : Type u) (_inst : Group X), GroundLaw (.small b) X ∧
      ∀ i, ∃ f : Y i →* X, Function.Injective f := by
  let c := max ℵ₀ #(Σ i, Y i)
  have hc : ℵ₀ ≤ c := le_max_left _ _
  obtain ⟨d,hcd,H,hH⟩ := commonBitTable c
  have fit (i : I) : ∃ f : Y i →* TwoTableAmbient H, Function.Injective f := by
    obtain ⟨A,hA⟩ := smallDerived_guest_request (derived_bound (h i)) hc hcd (common_bound Y i)
    exact hA H (hH A)
  cases b with
  | false =>
    refine ⟨TwoTableAmbient H,inferInstance,⟨small_of_bound ?_,by simp⟩,fit⟩
    exact twoPairing_derived_card _ (primeAxes_nsmul 2)
  | true =>
    refine ⟨TwoTableFourSlice H,inferInstance,⟨small_of_bound ?_,fun _ => ?_⟩,fun i => ?_⟩
    · exact fourSlice_derived_card _ (primeAxes_nsmul 2)
    · exact fourSlice_exponent _ (primeAxes_nsmul 2) (primeAxes_nsmul 2)
    obtain ⟨f,hf⟩ := fit i
    have hF (x : Y i) : f x ∈ TwoTableFourSlice H :=
      (fourSlice_iff _ (primeAxes_nsmul 2) (primeAxes_nsmul 2) (f x)).mpr
        (by rw [← map_pow,(h i).2 rfl x,map_one])
    exact ⟨f.codRestrict (TwoTableFourSlice H) hF,fun _ _ e => hf (congrArg Subtype.val e)⟩

#print axioms IU1645.commonBitTable
#print axioms IU1645.smallAmbient

end IU1645
end
