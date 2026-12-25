module
public import IU156Runs
public import JointGroupsSubgroupSizeExact
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.Group

/-!
Theorem 15.6.1, the non-2-Engel group case. The coordinates of a tuple
are P, Q, Q', W and d, in that order (printed pp. 299–300).
-/
@[expose] public section
open scoped Cardinal Classical commutatorElement
universe u
namespace IU.Root.Ch17.JointGroups.Boundary
noncomputable section

/-- Group identities may use any finite number of variables. -/
inductive GroupWord where
  | one
  | var (i : ℕ)
  | inv (p : GroupWord)
  | mul (p q : GroupWord)

def GroupWord.eval {G : Type u} [Group G] (v : ℕ → G) : GroupWord → G
  | .one => 1
  | .var i => v i
  | .inv p => (p.eval v)⁻¹
  | .mul p q => p.eval v * q.eval v

def GroupModels (E : Set (GroupWord × GroupWord)) (G : Type u) [Group G] : Prop :=
  ∀ e ∈ E, ∀ v : ℕ → G, e.1.eval v = e.2.eval v

variable {G H X : Type u} [Group G] [Group H]

theorem GroupWord.eval_map (m : G →* H) (v : ℕ → G) (p : GroupWord) :
    m (p.eval v) = p.eval (m ∘ v) := by
  induction p <;> simp_all only [GroupWord.eval, map_one, map_inv, map_mul, Function.comp_apply]

theorem GroupModels.subgroup_power {E : Set (GroupWord × GroupWord)} (h : GroupModels E G)
    (S : Subgroup (X → G)) : GroupModels E S := by
  intro e he v
  apply Subtype.ext
  funext r
  let m : S →* G := (Pi.evalMonoidHom (fun _ : X => G) r).comp S.subtype
  change m (e.1.eval v) = m (e.2.eval v)
  rw [GroupWord.eval_map, GroupWord.eval_map]
  exact h e he _

namespace Conjugation

def phi (b : Bool) (x y : Fin 5 → G) : Prop :=
  match b with
  | false => (y 4)⁻¹ * x 0 * y 4 = x 0
  | true => (x 4)⁻¹ * y 1 * x 4 = y 2 ∧ (x 4)⁻¹ * y 3 * x 4 = y 3

def psi (x y z : Fin 5 → G) : Prop :=
  x 0 * z 3 * (x 0)⁻¹ = y 1 * z 3 * (y 1)⁻¹ ∧
    y 1 * z 3 * (y 1)⁻¹ ≠ y 2 * z 3 * (y 2)⁻¹

/-- A common conjugation in any ambient group would transport the equality
to its negation. -/
theorem exclusion (G : Type u) [Group G] :
    IntervalExclusion (phi (G := G)) psi := by
  intro a b c d hA hC hW h
  have e := congrArg (MulAut.conj (b 4)).symm h.1
  simp only [map_mul, map_inv] at e
  simp only [MulAut.conj_symm_apply, show (b 4)⁻¹ * a 0 * b 4 = a 0 from hA,
    hC.1, hW.2] at e
  exact h.2 (h.1.symm.trans e)

theorem phi_map (m : G →* H) (hm : Function.Injective m)
    (b : Bool) (x y : Fin 5 → G) : phi b (m ∘ x) (m ∘ y) ↔ phi b x y := by
  cases b <;> simp only [phi, Function.comp_apply, ← map_inv, ← map_mul, hm.eq_iff]

theorem psi_map (m : G →* H) (hm : Function.Injective m)
    (x y z : Fin 5 → G) : psi (m ∘ x) (m ∘ y) (m ∘ z) ↔ psi x y z := by
  simp only [psi, Function.comp_apply, ← map_inv, ← map_mul, ne_eq, hm.eq_iff]

/-- The exceptional law in the text, with Mathlib's group commutator convention. -/
theorem two_engel_iff (q w : G) : ⁅⁅q, w⁆, w⁆ = 1 ↔ Commute (q * w * q⁻¹) w := by
  have e : ⁅⁅q, w⁆, w⁆ = ⁅q * w * q⁻¹, w⁆ := by
    simp only [commutatorElement_def]
    group
  rw [e, commutatorElement_eq_one_iff_commute]

theorem active_ne (q w : G) (hne : ⁅⁅q, w⁆, w⁆ ≠ 1) :
    q * w * q⁻¹ ≠ (w⁻¹ * q * w) * w * (w⁻¹ * q * w)⁻¹ := by
  intro h
  apply hne
  apply (two_engel_iff q w).mpr
  change q * w * q⁻¹ * w = w * (q * w * q⁻¹)
  calc
    _ = w * ((w⁻¹ * q * w) * w * (w⁻¹ * q * w)⁻¹) := by group
    _ = _ := congrArg (w * ·) h.symm

variable [LinearOrder X]

/-- At a coordinate needing C and W use w. If C alone or C and A
are required use P. Otherwise the identity suffices. -/
def tuple (f : X → X → Bool) (q w : G) (i : X) : Fin 5 → Run f → G :=
  ![fun r => if i ∈ r.block then q * w else 1,
    fun r => if i ∈ r.block then q else 1,
    fun r => if i ∈ r.block then w⁻¹ * q * w else 1,
    fun r => if r.top = i then w else 1,
    fun r => if r.C i then (if r.W i then w else q * w) else 1]

theorem realize (f : X → X → Bool) (q w : G) (hne : ⁅⁅q, w⁆, w⁆ ≠ 1) :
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
          simp [tuple, hi, hc, hw]
        · simp [tuple, hi, hc]
      · simp [tuple, hi, -mul_ite, -ite_mul]
    | true =>
      constructor
      · funext r
        by_cases hj : j ∈ r.block
        · have hc : r.C i := ⟨j, hj, hij, hb⟩
          by_cases hw : r.W i
          · simp [tuple, hj, hc, hw]
          · simp [tuple, hj, hc, hw]
            group
        · simp [tuple, hj, -mul_ite, -ite_mul]
      · funext r
        by_cases ht : r.top = j
        · have hw : r.W i := by rw [Run.W, ht]; exact ⟨hij, hb⟩
          by_cases hc : r.C i <;> simp [tuple, ht, hc, hw]
        · simp [tuple, ht, -mul_ite, -ite_mul]
  · intro i j k hij hjk hz
    constructor
    · funext r
      by_cases ht : r.top = k
      · have he := run_same r hij hjk hz ht
        by_cases hj : j ∈ r.block <;> simp [tuple, ht, he, hj]
      · simp [tuple, ht]
    · obtain ⟨r, ht, _, hj⟩ := run_common hij hjk hz
      intro h
      apply active_ne q w hne
      simpa [tuple, ht, hj] using congrFun h r

/-- Pass to the subgroup generated by the tuple entries. -/
theorem generated_pattern {c : Cardinal.{u}} (hc : ℵ₀ ≤ c)
    {E : Set (GroupWord × GroupWord)} (hG : GroupModels E G)
    (q w : G) (hne : ⁅⁅q, w⁆, w⁆ ≠ 1) (f : IntervalOrdinal c → IntervalOrdinal c → Bool) :
    ∃ S : Subgroup (Run f → G), Cardinal.mk S ≤ c ∧ GroupModels E S ∧
      ∃ a : IntervalOrdinal c → Fin 5 → S, IntervalRealizes phi psi f a := by
  let t := tuple f q w
  let S := Subgroup.closure (tupleEntries t)
  have ht : ∀ i j, t i j ∈ S := fun i j => Subgroup.subset_closure ⟨(i, j), rfl⟩
  let a : IntervalOrdinal c → Fin 5 → S := fun i j => ⟨t i j, ht i j⟩
  have hinj : Function.Injective S.subtype := Subtype.val_injective
  have hr := realize f q w hne
  refine ⟨S, subgroup_closure_card_le hc (tupleEntries_card hc t), hG.subgroup_power S, a, ?_, ?_⟩
  · intro i j hij
    exact (phi_map S.subtype hinj _ _ _).mp (hr.1 hij)
  · intro i j k hij hjk hz
    exact (psi_map S.subtype hinj _ _ _).mp (hr.2 hij hjk hz)

/-- Theorem 15.6.1, lower bound for every group variety with a non-2-Engel
member. Hosts are arbitrary groups and embeddings have no extra requirements. -/
theorem lower {c d : Cardinal.{u}} (hc : c.IsRegular) (huc : ℵ₀ < c)
    (hd : ℵ₀ ≤ d) (hdc : d < c) (hlarge : c < 2 ^ d) (L : IntervalLadderSystem c d)
    {E : Set (GroupWord × GroupWord)} (hG : GroupModels E G)
    (q w : G) (hne : ⁅⁅q, w⁆, w⁆ ≠ 1)
    {I : Type u} (Y : I → Type u) [∀ i, Group (Y i)]
    (hHost : ∀ i, Cardinal.mk (Y i) ≤ c)
    (hCover : ∀ (A : Type u) [Group A], Cardinal.mk A ≤ c → GroupModels E A →
      ∃ i, ∃ m : A →* Y i, Function.Injective m) : 2 ^ d ≤ Cardinal.mk I := by
  apply lower_from_patterns hc huc hd hdc hlarge L (fun i => Fin 5 → Y i)
    (fun _ => phi) (fun _ => psi) (fun i => interval_finite_tuple_card hc.1 (hHost i) 5)
    (fun i => exclusion (Y i))
  intro f
  obtain ⟨S, hS, hE, a, ha⟩ := generated_pattern hc.1 hG q w hne f
  obtain ⟨i, m, hm⟩ := hCover S hS hE
  exact ⟨i, _, intervalRealizes_map (fun x => m ∘ x)
    (fun b x y => (phi_map m hm b x y).mpr)
    (fun x y z => (psi_map m hm x y z).mpr) ha⟩

#print axioms two_engel_iff
#print axioms exclusion
#print axioms generated_pattern
#print axioms lower

end Conjugation
end
end IU.Root.Ch17.JointGroups.Boundary
