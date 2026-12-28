import FiniteContexts1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable {A : Type (u+1)} {f : ZFSet.{u} × ZFSet.{u} → Prop} (U : Space M)

theorem parameter_list {S : Set ZFSet.{u}} (s : S.Finite) (h : ∅ ∈ M) :
    ∃ v, Params M v ∧ ∀ x ∈ S, x ∈ M → ∃ i, v i = x := by
  induction S, s using Set.Finite.induction_on with
  | empty => exact ⟨fun _ => ∅,fun _ => h,by simp⟩
  | @insert x S _ _ a =>
    obtain ⟨v,p,k⟩ := a
    by_cases xm : x ∈ M
    · refine ⟨push x v,p.cons xm,?_⟩
      rintro y (rfl|i) m
      · exact ⟨0,rfl⟩
      obtain ⟨j,rfl⟩ := k y i m
      exact ⟨j+1,rfl⟩
    refine ⟨v,p,?_⟩
    rintro y (rfl|i) m
    · exact (xm m).elim
    exact k y i m

include U in
theorem defin_pure (z : ∅ ∈ M) (d : Defin M (More (Param M)) f) :
    ∃ v, Params M v ∧ ∃ a : Sentence, ∀ x ∈ M, ∀ y ∈ M,
      Holds M (push y (push x v)) a ↔ f (y,x) := by
  obtain ⟨S,s,q⟩ := defin_finite U d
  let r := fun (x : ZFSet.{u}) (_ : ZFSet.{u} × ZFSet.{u}) => x
  have j : Function.Injective r := fun _ _ k => congrFun k (∅,∅)
  obtain ⟨v,p,k⟩ := parameter_list (s.preimage j.injOn) z
  have u : Nonempty (Test (root M v).more f) := by
    apply q
    intro x h a
    cases a with
    | new => exact ⟨Slot.new⟩
    | old m =>
      cases m with
      | arg => exact ⟨input.up⟩
      | @const x l =>
        obtain ⟨i,rfl⟩ := k x h l
        exact ⟨(parameter p i).up⟩
  obtain ⟨a,l⟩ := u.some
  exact ⟨v,p,a,fun x m y n => l (y,x) ⟨n,m⟩⟩

include U in
theorem model_collection_ground (z : ∅ ∈ M) (c : ModelCollection M) : GroundCollection M := by
  intro X m f d
  obtain ⟨v,p,a,k⟩ := defin_pure U z d
  obtain ⟨Y,u,h⟩ := c m p a
  refine ⟨Y,u,?_⟩
  rintro x i ⟨y,j,s⟩
  have l := k _ (U.down m i)
  obtain ⟨w,r,b⟩ := h _ i ⟨y,j,(l _ j).mpr s⟩
  exact ⟨w,r,(l _ (U.down u r)).mp b⟩

theorem TransitiveZFC.ordinary (Z : TransitiveZFC M) : GroundCollection M :=
  model_collection_ground Z.toSpace (Z.down Z.infinity omega_zero) Z.collection

theorem ordinary_zfc (B : Ground M l) (Z : TransitiveZFC M) {P : InternalForcing M}
    {G : Set P.Conditions} (g : Generic P G) : TransitiveZFC (extension P G) :=
  ⟨generic_space B.axioms g,stock_in_extension P g B.axioms.basic Z.infinity,
    fun {_} m => ordinary_unions B g m,ordinary_collection B g Z.ordinary,
    ordinary_choice B g Z.ordinary Z.choice⟩

end IU1634.Internal
