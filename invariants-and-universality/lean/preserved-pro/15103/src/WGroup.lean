import WGUnit
import WGroupDefs
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! The third layer, diagonal obstruction, and one-block presentation. -/

noncomputable section
namespace Width
open Width15103 Cardinal
open scoped commutatorElement
universe u

namespace UTri
variable {I : Type u} {p : ℕ} [Fact p.Prime]

theorem card_eq (I : Type u) [Infinite I] (p : ℕ) [Fact p.Prime] :
    #(UTri I p) = #I := by
  let e : UTri I p ≃ ((I →₀ ZMod p) × (I →₀ ZMod p) × ZMod p × ZMod p ×
      (I →₀ ZMod p) × ZMod p) :=
    ⟨fun x => (x.a, x.b, x.c, x.d, x.e, x.z),
     fun (a,b,c,d,e,z) => ⟨a,b,c,d,e,z⟩, fun _ => rfl, fun _ => rfl⟩
  have hi := aleph0_le_mk I
  have hl : lift.{u} #(ZMod p) ≤ #I :=
    le_trans (lift_le_aleph0.mpr (lt_aleph0_of_finite _).le) hi
  have hn : lift.{u} #(ZMod p) ≠ 0 := by simp [(Fact.out : Nat.Prime p).ne_zero]
  rw [mk_congr e]
  simp only [mk_prod, mk_finsupp_lift_of_infinite, lift_id, lift_uzero,
    max_eq_left hl, Cardinal.mul_eq_left hi hl hn, Cardinal.mul_eq_right hi hl hn,
    Cardinal.mul_eq_self hi]

def row (i : I) : UTri I p := ⟨Finsupp.single i 1,0,0,0,0,0⟩
def col (i : I) : UTri I p := ⟨0,Finsupp.single i 1,0,0,0,0⟩
def last (r : ZMod p) : UTri I p := ⟨0,0,r,0,0,0⟩
def mid : UTri I p := ⟨0,0,0,1,0,0⟩
def topLine (r : ZMod p) : UTri I p := ⟨0,0,0,0,0,r⟩

theorem diag (i : I) : ⁅(row i : UTri I p), (col i : UTri I p)⁆ = (mid : UTri I p) := by
  simp [commutatorElement_def, row, col, mid, mul_def, inv_def]

theorem offDiag (i j : I) (h : i ≠ j) : ⁅(row i : UTri I p), (col j : UTri I p)⁆ = 1 := by
  rw [commutatorElement_eq_one_iff_mul_comm]
  simp [row, col, mul_def, Finsupp.single_eq_of_ne h]

theorem top_comm (r : ZMod p) : ⁅(mid : UTri I p), (last r : UTri I p)⁆ = topLine r := by
  simp [commutatorElement_def, last, mid, topLine, mul_def, inv_def]

theorem top_ne : (topLine 1 : UTri I p) ≠ 1 :=
  fun h => one_ne_zero (congrArg UTri.z h : (1 : ZMod p) = 0)

theorem groupDiag : GroupDiag (UTri I p) I := by
  refine ⟨row, col, mid, last 1, diag, offDiag, ?_⟩
  rw [top_comm]
  exact top_ne

theorem triple (x y t : UTri I p) : ∃ r, ⁅⁅x,y⁆,t⁆ = topLine r := by
  let v := ⁅x,y⁆
  have hv : v.a = 0 ∧ v.b = 0 ∧ v.c = 0 := by
    simp [v, commutatorElement_def, mul_def, inv_def]
  refine ⟨v.d * t.c - dot t.a v.e, ?_⟩
  change ⁅v,t⁆ = _
  rw [commutatorElement_def, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
  simp [mul_def, topLine, hv.1, hv.2.1, hv.2.2, add_comm]
  abel

theorem top_central (r : ZMod p) : (topLine r : UTri I p) ∈ Subgroup.center _ := by
  rw [Subgroup.mem_center_iff]
  intro x
  simp [mul_def, topLine, add_comm]

theorem thirdOrder (hp : 3 < p) : ThirdOrder (UTri I p) p := by
  refine ⟨topLine 1, orderOf_eq_prime (pow_prime hp _) top_ne, fun x y t => ?_⟩
  obtain ⟨r, hr⟩ := triple x y t
  refine ⟨r.val, ?_⟩
  rw [hr, pow_formula]
  simp [topLine]

theorem oneGroup [Infinite I] : OneGroup (UTri I p) I := by
  let N := Subgroup.center (UTri I p)
  let π := QuotientGroup.mk' N
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective N
  refine ⟨_, inferInstance, π, hπ, ?_, ?_, ?_⟩
  · intro a b c
    obtain ⟨x, rfl⟩ := hπ a
    obtain ⟨y, rfl⟩ := hπ b
    obtain ⟨t, rfl⟩ := hπ c
    obtain ⟨r, hr⟩ := triple x y t
    rw [← map_commutatorElement, ← map_commutatorElement, hr]
    exact (QuotientGroup.eq_one_iff _).mpr (top_central _)
  · intro x y hx
    have h : x ∈ Subgroup.center (UTri I p) := (QuotientGroup.eq_one_iff x).mp hx
    exact commutatorElement_eq_one_iff_mul_comm.mpr ((Subgroup.mem_center_iff.mp h) y).symm
  · obtain ⟨e⟩ := Cardinal.eq.mp (card_eq I p).symm
    refine ⟨π ∘ e, ?_⟩
    rw [Set.range_eq_univ.mpr (hπ.comp e.surjective), Subgroup.closure_univ]

end UTri

theorem group_witness (I : Type u) [Infinite I] (p : ℕ) [Fact p.Prime] (hp : 3 < p) :
    ∃ (G : Type u) (_inst : Group G), #G = #I ∧ (∀ g : G, g ^ p = 1) ∧
      OneGroup G I ∧ GroupDiag G I ∧ ThirdOrder G p :=
  ⟨UTri I p, inferInstance, UTri.card_eq I p, UTri.pow_prime hp,
    UTri.oneGroup, UTri.groupDiag, UTri.thirdOrder hp⟩

end Width
