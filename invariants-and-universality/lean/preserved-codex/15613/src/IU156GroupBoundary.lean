module
public import IU156CubeGroupTests
public import IU156ThreeTransfer
public import IU156GroupHost
public import Mathlib.Algebra.Field.ULift
public import Mathlib.Algebra.Field.ZMod

/-! Theorem 15.6.1, all group clauses. -/
@[expose] public section
open scoped Cardinal commutatorElement Classical
universe u
namespace IU.Root.Ch17.JointGroups.Boundary
noncomputable section

variable {G : Type u} [Group G]
variable {c d : Cardinal.{u}} {E : Set (GroupWord × GroupWord)}

def GroupCover (c : Cardinal.{u}) (E : Set (GroupWord × GroupWord))
    {I : Type u} (Y : I → Type u) [∀ i, Group (Y i)] : Prop :=
  ∀ (A : Type u) [Group A], Cardinal.mk A ≤ c → GroupModels E A →
    ∃ i, ∃ m : A →* Y i, Function.Injective m

abbrev F3 := ULift.{u} (ZMod 3)

open Cube.Element in
theorem group_exceptional_lower (hc : c.IsRegular) (huc : ℵ₀ < c)
    (hd : ℵ₀ ≤ d) (hdc : d < c) (hlarge : c < 2 ^ d) (L : IntervalLadderSystem c d)
    (hG : GroupModels E G) (h : ∀ x y : G, ⁅⁅x,y⁆,y⁆ = 1)
    (a b t : G) (hne : ⁅⁅a,b⁆,t⁆ ≠ 1)
    {I : Type u} (Y : I → Type u) [∀ i, Group (Y i)]
    (hHost : ∀ i, Cardinal.mk (Y i) ≤ c) (hCover : GroupCover c E Y) :
    2 ^ d ≤ Cardinal.mk I := by
  apply lower_from_patterns hc huc hd hdc hlarge L (fun i => Fin 13 → Y i)
    (fun _ => phi) (fun _ => psi)
    (fun i => interval_finite_tuple_card hc.1 (hHost i) 13) (fun i => exclusion (Y i))
  intro f
  have hE : GroupModels E (Cube.Element F3.{u} f) :=
    GroupThree.transfer h a b t hne hG repeated_mathlib power_three
  have hk : Cardinal.mk F3.{u} ≤ c := Cardinal.mk_le_aleph0.trans hc.1
  obtain ⟨i,m,hm⟩ := hCover _ (group_card hc.1 hk f).le hE
  exact ⟨i,_,intervalRealizes_map (fun x => m ∘ x)
    (phi_map m) (psi_map m hm) (realize f F3.{u})⟩

def GroupSharp (c d : Cardinal.{u}) (E : Set (GroupWord × GroupWord)) : Prop :=
  (∀ (I : Type u) (Y : I → Type u) [∀ i, Group (Y i)],
    (∀ i, Cardinal.mk (Y i) ≤ c) → GroupCover c E Y → 2 ^ d ≤ Cardinal.mk I) ∧
  ((2 : Cardinal.{u}) ^ c = 2 ^ d →
    ∃ (I : Type u) (Y : I → Type u) (inst : ∀ i, Group (Y i)), letI := inst
    Cardinal.mk I = 2 ^ d ∧ (∀ i, Cardinal.mk (Y i) ≤ c) ∧ GroupCover c E Y)

theorem group_negative_sharp (hc : c.IsRegular) (huc : ℵ₀ < c) (hb : HypothesisB c d)
    (hG : GroupModels E G) (a b t : G) (hne : ⁅⁅a,b⁆,t⁆ ≠ 1) : GroupSharp c d E := by
  obtain ⟨hd,hdc,hlarge,⟨L⟩⟩ := hb
  have lo (I : Type u) (Y : I → Type u) [∀ i, Group (Y i)]
      (hHost : ∀ i, Cardinal.mk (Y i) ≤ c) (hCover : GroupCover c E Y) :
      2 ^ d ≤ Cardinal.mk I := by
    by_cases h : ∀ x y : G, ⁅⁅x,y⁆,y⁆ = 1
    · exact group_exceptional_lower hc huc hd hdc hlarge L hG h a b t hne Y hHost hCover
    · push Not at h
      obtain ⟨q,w,hw⟩ := h
      exact Conjugation.lower hc huc hd hdc hlarge L hG q w hw Y hHost hCover
  refine ⟨lo,fun h => ?_⟩
  obtain ⟨I,Y,inst,hI,hY,hall⟩ := group_count hc.1
  have hcov : GroupCover c E Y := fun S _ hs _ => hall S hs
  exact ⟨I,Y,inst,le_antisymm (hI.trans_eq h) (lo I Y hY hcov),hY,hcov⟩

/-- Theorem 15.6.1, group row. The positive statement requires all
identities of the host. The negative one places no laws on the hosts. -/
theorem group_boundary (E : Set (GroupWord × GroupWord))
    (hc : c.IsRegular) (huc : ℵ₀ < c) :
    (GroupLaw.{u} E → HypothesisA c →
      ∃ (B : Type u) (_ : Group B), Cardinal.mk B ≤ c ∧ GroupModels E B ∧
        ∀ (A : Type u) [Group A], Cardinal.mk A ≤ c → GroupModels E A →
          ∃ e : A →* B, Function.Injective e) ∧
    (¬ GroupLaw.{u} E → ∀ d, HypothesisB c d → GroupSharp c d E) := by
  refine ⟨group_positive E hc.1,?_⟩
  intro h d hb
  unfold GroupLaw at h
  push Not at h
  obtain ⟨A,inst,hA,a,b,t,hne⟩ := h
  exact group_negative_sharp hc huc hb hA a b t hne

#print axioms group_exceptional_lower
#print axioms group_negative_sharp
#print axioms group_boundary
end
end IU.Root.Ch17.JointGroups.Boundary
