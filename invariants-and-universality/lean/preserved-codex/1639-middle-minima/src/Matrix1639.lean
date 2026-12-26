import Canvas1639

/-! A single ground decoder for matrices with entries in the fixed section group. The set of rows may be a proper subcarrier. -/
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
variable {A : Type u} [AddCommGroup A] {I : Type u}

def Universal (κ : Cardinal.{u}) (F : Slot κ → Slot κ → C) : Prop :=
  ∀ I : Type u, #I ≤ κ → ∀ M : I → I → C, ∃ r c : I → Slot κ,
    ∀ i j, F (r i) (c j) = M i j

theorem universal (h : HypothesisA κ) (hs : #C ≤ κ) :
    ∃ F : Slot κ → Slot κ → C, Universal κ F := by
  classical
  obtain ⟨H,hH⟩ := h.2
  let a := toOrdinalSlots hs
  let b := Function.invFun a
  let pair (x y : Slot κ) : Fin 2 → Slot κ := fun i => if i = 0 then x else y
  refine ⟨fun x y => b (H (pair x y)),fun I hi M => ?_⟩
  let s := toOrdinalSlots hi
  let t : I × I ↪ Slot κ × Slot κ := s.prodMap s
  let g := Function.extend t (fun p => a (M p.1 p.2)) (fun _ => a 1)
  obtain ⟨l,hl⟩ := hH (fun p => g (p 0,p 1))
  refine ⟨fun i => l 0 (s i),fun i => l 1 (s i),fun i j => ?_⟩
  have e : pair (l 0 (s i)) (l 1 (s j)) = fun k => l k (pair (s i) (s j) k) := by
    funext k
    fin_cases k <;> rfl
  change b (H (pair (l 0 (s i)) (l 1 (s j)))) = _
  rw [e,hl (pair (s i) (s j))]
  change b (g (t (i,j))) = _
  rw [show g (t (i,j)) = a (M i j) from t.injective.extend_apply _ _ _]
  exact Function.leftInverse_invFun a.injective _

def Handles (κ : Cardinal.{u}) (n : ℕ) (t : A →+ A →+ Additive C) : Prop :=
  ∀ I : Type u, #I ≤ κ → ∀ d : I → ℕ, (∀ i, d i ∣ n) →
    ∀ M : I → I → Additive C, (∀ i j, d i • M i j = 0 ∧ d j • M i j = 0) →
    ∃ r c : I → A, (∀ i, d i • r i = 0 ∧ d i • c i = 0) ∧ ∀ i j, t (r i) (c j) = M i j

open scoped DirectSum
theorem cyclic_killed (n : ℕ) (d : I → ℕ) (h : ∀ i, d i ∣ n)
    (x : ⨁ i, IntCyclic (d i)) : n • x = 0 := by
  classical
  induction x using DirectSum.induction_on with
  | zero => rw [smul_zero]
  | add _ _ ha hb => rw [smul_add,ha,hb,zero_add]
  | of i x =>
    obtain ⟨k,rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (d i : ℤ)) x
    change n • DirectSum.of (fun i => IntCyclic (d i)) i (k : IntCyclic (d i)) = 0
    have he := intCyclicOne_annihilated (d i)
    rw [natCast_zsmul] at he
    rw [intCyclicCoe_as_zsmul,← map_nsmul,smul_comm n,
      nsmul_zero_of_dvd he (h i),smul_zero,map_zero]

end IU1639.NamedGroup.Middle
