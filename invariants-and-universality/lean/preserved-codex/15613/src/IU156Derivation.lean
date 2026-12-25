module
public import IU156Runs
public import IU156Identities
public import IU156Subalgebra
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Data.Fin.VecNotation

/-!
Theorem 15.6.1, the non-2-Engel Lie algebra case, printed pp. 299–300.
The ambient tests use only Lie ring operations.
-/
@[expose] public section
open scoped Cardinal Classical
universe u
namespace IU.Root.Ch17.JointGroups.Boundary
noncomputable section

def LieModels {K : Type u} [Field K] (E : Set (AdditiveWord K × AdditiveWord K))
    (G : Type u) [LieRing G] [LieAlgebra K G] :=
  AdditiveModels E (fun x y : G => ⁅x, y⁆) (fun k x => k • x)

namespace Derivation

variable {K G H X : Type u} [Field K] [LieRing G] [LieRing H]

/-- The pointwise Lie structure on the power indexed by the runs. -/
local instance liePower (X G : Type u) [LieRing G] : LieRing (X → G) where
  bracket x y r := ⁅x r, y r⁆
  add_lie x y z := funext fun r => add_lie (x r) (y r) (z r)
  lie_add x y z := funext fun r => lie_add (x r) (y r) (z r)
  lie_self x := funext fun r => lie_self (x r)
  leibniz_lie x y z := funext fun r => leibniz_lie (x r) (y r) (z r)

local instance liePowerField (K X G : Type u) [Field K] [LieRing G] [LieAlgebra K G] :
    LieAlgebra K (X → G) where
  lie_smul t x y := funext fun r => lie_smul t (x r) (y r)

theorem power_apply (x y : X → G) (r : X) : ⁅x, y⁆ r = ⁅x r, y r⁆ := rfl

theorem power_models [LieAlgebra K G] {E : Set (AdditiveWord K × AdditiveWord K)}
    (h : LieModels E G) (S : LieSubalgebra K (X → G)) : LieModels E S :=
  AdditiveModels.of_coordinates h (fun x : S => x.val) Subtype.val_injective
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)

theorem span_card [LieAlgebra K G] {c : Cardinal.{u}} (hc : ℵ₀ ≤ c)
    (hK : Cardinal.mk K ≤ c) {S : Set G} (hS : Cardinal.mk S ≤ c) :
    Cardinal.mk (LieSubalgebra.lieSpan K G S) ≤ c := by
  obtain ⟨T, hST, hT, ht⟩ := generated_submodule_card (fun x y : G => ⁅x, y⁆) hc hK hS
  let U : LieSubalgebra K G :=
    { T with lie_mem' := fun {x y} hx hy => hT x hx y hy }
  have h : LieSubalgebra.lieSpan K G S ≤ U := LieSubalgebra.lieSpan_le.mpr hST
  exact (Cardinal.mk_le_mk_of_subset (show (LieSubalgebra.lieSpan K G S : Set G) ⊆ U from h)).trans ht

/-- The five entries are P, Q, Q', W and d, in that order. -/
def phi (b : Bool) (x y : Fin 5 → G) : Prop :=
  match b with
  | false => ⁅y 4, x 0⁆ = 0
  | true => ⁅x 4, y 1⁆ = y 2 ∧ ⁅x 4, y 3⁆ = 0

def psi (x y z : Fin 5 → G) : Prop :=
  ⁅x 0, z 3⁆ = ⁅y 1, z 3⁆ ∧ ⁅y 2, z 3⁆ ≠ 0

/-- Apply ad d to the first equality in an arbitrary Lie ring. -/
theorem exclusion (G : Type u) [LieRing G] :
    IntervalExclusion (phi (G := G)) psi := by
  intro a b c d hA hC hW h
  have e := congrArg (fun t => ⁅b 4, t⁆) h.1
  simp only [leibniz_lie, show ⁅b 4, a 0⁆ = 0 from hA, hC.1, hW.2, zero_lie,
    lie_zero, add_zero] at e
  exact h.2 e.symm

theorem phi_map (m : G →+ H) (hm : Function.Injective m)
    (hl : ∀ x y, m ⁅x, y⁆ = ⁅m x, m y⁆)
    (b : Bool) (x y : Fin 5 → G) : phi b (m ∘ x) (m ∘ y) ↔ phi b x y := by
  have hz (x : G) : m x = 0 ↔ x = 0 := by rw [← map_zero m, hm.eq_iff]
  cases b <;> simp only [phi, Function.comp_apply, ← hl, hz, hm.eq_iff]

theorem psi_map (m : G →+ H) (hm : Function.Injective m)
    (hl : ∀ x y, m ⁅x, y⁆ = ⁅m x, m y⁆)
    (x y z : Fin 5 → G) : psi (m ∘ x) (m ∘ y) (m ∘ z) ↔ psi x y z := by
  have hz (x : G) : m x = 0 ↔ x = 0 := by rw [← map_zero m, hm.eq_iff]
  simp only [psi, Function.comp_apply, ← hl, ne_eq, hz, hm.eq_iff]

variable [LinearOrder X]

/-- At a coordinate needing C and W use w. If C alone or C and A
are required use P. Otherwise zero suffices. -/
def tuple (f : X → X → Bool) (q w : G) (i : X) : Fin 5 → Run f → G :=
  ![fun r => if i ∈ r.block then q + w else 0,
    fun r => if i ∈ r.block then q else 0,
    fun r => if i ∈ r.block then ⁅w, q⁆ else 0,
    fun r => if r.top = i then w else 0,
    fun r => if r.C i then (if r.W i then w else q + w) else 0]

theorem realize (f : X → X → Bool) (q w : G) (hne : ⁅⁅q, w⁆, w⁆ ≠ 0) :
    IntervalRealizes phi psi f (tuple f q w) := by
  constructor
  · intro i j hij
    cases hb : f i j with
    | false =>
      unfold phi
      funext r
      by_cases hi : i ∈ r.block
      · have ha : r.A j := ⟨i, hi, hij, hb⟩
        by_cases hc : r.C j
        · have hw : ¬ r.W j := fun h => run_tasks r j ⟨ha, hc, h⟩
          simp [tuple, power_apply, hi, hc, hw, -lie_add, -add_lie]
        · simp [tuple, power_apply, hi, hc]
      · simp [tuple, power_apply, hi]
    | true =>
      constructor
      · funext r
        by_cases hj : j ∈ r.block
        · have hc : r.C i := ⟨j, hj, hij, hb⟩
          by_cases hw : r.W i
          · simp [tuple, power_apply, hj, hc, hw]
          · simp [tuple, power_apply, hj, hc, hw]
        · simp [tuple, power_apply, hj]
      · funext r
        by_cases ht : r.top = j
        · have hw : r.W i := by rw [Run.W, ht]; exact ⟨hij, hb⟩
          by_cases hc : r.C i <;> simp [tuple, power_apply, ht, hc, hw]
        · simp [tuple, power_apply, ht]
  · intro i j k hij hjk hz
    constructor
    · funext r
      by_cases ht : r.top = k
      · have he := run_same r hij hjk hz ht
        by_cases hj : j ∈ r.block <;> simp [tuple, power_apply, ht, he, hj]
      · simp [tuple, power_apply, ht]
    · obtain ⟨r, ht, _, hj⟩ := run_common hij hjk hz
      intro h
      have he : ⁅⁅w, q⁆, w⁆ = 0 := by
        simpa [tuple, power_apply, ht, hj] using congrFun h r
      rw [← lie_skew w q, neg_lie, neg_eq_zero] at he
      exact hne he

/-- Pass to the Lie subalgebra generated by the tuple entries. -/
theorem generated_pattern [LieAlgebra K G] {c : Cardinal.{u}} (hc : ℵ₀ ≤ c)
    (hK : Cardinal.mk K ≤ c) {E : Set (AdditiveWord K × AdditiveWord K)} (hG : LieModels E G)
    (q w : G) (hne : ⁅⁅q, w⁆, w⁆ ≠ 0) (f : IntervalOrdinal c → IntervalOrdinal c → Bool) :
    ∃ S : LieSubalgebra K (Run f → G), Cardinal.mk S ≤ c ∧ LieModels E S ∧
      ∃ a : IntervalOrdinal c → Fin 5 → S, IntervalRealizes phi psi f a := by
  let t := tuple f q w
  let S := LieSubalgebra.lieSpan K (Run f → G) (tupleEntries t)
  have ht : ∀ i j, t i j ∈ S := fun i j => LieSubalgebra.subset_lieSpan ⟨(i, j), rfl⟩
  let a : IntervalOrdinal c → Fin 5 → S := fun i j => ⟨t i j, ht i j⟩
  let m : S →+ (Run f → G) := ⟨⟨Subtype.val, rfl⟩, fun _ _ => rfl⟩
  have hinj : Function.Injective m := Subtype.val_injective
  have hl : ∀ x y, m ⁅x, y⁆ = ⁅m x, m y⁆ := fun _ _ => rfl
  have hr := realize f q w hne
  refine ⟨S, span_card hc hK (tupleEntries_card hc t), power_models hG S, a, ?_, ?_⟩
  · intro i j hij
    exact (phi_map m hinj hl _ _ _).mp (hr.1 hij)
  · intro i j k hij hjk hz
    exact (psi_map m hinj hl _ _ _).mp (hr.2 hij hjk hz)

/-- Theorem 15.6.1, lower bound for every Lie algebra variety with a
non-2-Engel member. Only additive and bracket preservation are required
for embeddings into arbitrary Lie rings. -/
theorem lower [LieAlgebra K G] {c d : Cardinal.{u}} (hc : c.IsRegular) (huc : ℵ₀ < c)
    (hd : ℵ₀ ≤ d) (hdc : d < c) (hlarge : c < 2 ^ d) (L : IntervalLadderSystem c d)
    (hK : Cardinal.mk K ≤ c) {E : Set (AdditiveWord K × AdditiveWord K)} (hG : LieModels E G)
    (q w : G) (hne : ⁅⁅q, w⁆, w⁆ ≠ 0)
    {I : Type u} (Y : I → Type u) [∀ i, LieRing (Y i)]
    (hHost : ∀ i, Cardinal.mk (Y i) ≤ c)
    (hCover : ∀ (A : Type u) [LieRing A] [LieAlgebra K A], Cardinal.mk A ≤ c → LieModels E A →
      ∃ i, ∃ m : A →+ Y i, Function.Injective m ∧ ∀ x y, m ⁅x, y⁆ = ⁅m x, m y⁆) :
    2 ^ d ≤ Cardinal.mk I := by
  apply lower_from_patterns hc huc hd hdc hlarge L (fun i => Fin 5 → Y i)
    (fun _ => phi) (fun _ => psi) (fun i => interval_finite_tuple_card hc.1 (hHost i) 5)
    (fun i => exclusion (Y i))
  intro f
  obtain ⟨S, hS, hE, a, ha⟩ := generated_pattern hc.1 hK hG q w hne f
  obtain ⟨i, m, hm, hl⟩ := hCover S hS hE
  exact ⟨i, _, intervalRealizes_map (fun x => m ∘ x)
    (fun b x y => (phi_map m hm hl b x y).mpr)
    (fun x y z => (psi_map m hm hl x y z).mpr) ha⟩

#print axioms exclusion
#print axioms span_card
#print axioms generated_pattern
#print axioms lower

end Derivation
end
end IU.Root.Ch17.JointGroups.Boundary
