import IU981Base
import DJKEmbedding

/-! Theorem 9.8.1. The same eventual-equality relation on X is used
for every tree. Coordinates are numbered by the discrete row alphabets. -/
namespace InvariantsUniversality.DoubleLarge
open Set Function MeasureTheory

def eventual : Setoid B where
  r := Tail
  iseqv := by
    constructor
    · exact fun _ => ⟨0, fun _ _ => rfl⟩
    · rintro _ _ ⟨k,h⟩
      exact ⟨k, fun i hi => (h i hi).symm⟩
    · rintro _ _ _ ⟨k,h⟩ ⟨m,g⟩
      exact ⟨max k m, fun i hi => (h i ((le_max_left _ _).trans hi)).trans
        (g i ((le_max_right _ _).trans hi))⟩

namespace TailStage

/-- The orbit code for independent permutations of the first n letters
in the first n coordinates. All other letters keep their own code. -/
def code (n : ℕ) (x : B) : B := fun i =>
  if i < n ∧ x i < n then 0 else x i + 1

def stage (n : ℕ) : Setoid B := Setoid.ker (code n)

/-- At each changed coordinate the two letters may simply be swapped. -/
theorem stage_iff (n : ℕ) (x y : B) :
    stage n x y ↔ ∀ i, x i = y i ∨ (i < n ∧ x i < n ∧ y i < n) := by
  change code n x = code n y ↔ _
  rw [funext_iff]
  apply forall_congr'
  intro i
  simp only [code]
  constructor
  · intro h
    by_cases hx : i < n ∧ x i < n
    · rw [ite_eq_left hx] at h
      by_cases hy : i < n ∧ y i < n
      · exact Or.inr ⟨hx.1,hx.2,hy.2⟩
      · rw [ite_eq_right hy] at h
        exact False.elim ((Nat.succ_ne_zero _) h.symm)
    · rw [ite_eq_right hx] at h
      by_cases hy : i < n ∧ y i < n
      · rw [ite_eq_left hy] at h
        exact False.elim ((Nat.succ_ne_zero _) h)
      · rw [ite_eq_right hy] at h
        exact Or.inl (Nat.succ.inj h)
  · rintro (he | ⟨hi,hx,hy⟩)
    · rw [he]
    · rw [ite_eq_left ⟨hi,hx⟩,ite_eq_left ⟨hi,hy⟩]

theorem increasing : Monotone stage := by
  intro m n h
  refine Setoid.le_def.mpr fun {x y} hxy => (stage_iff _ _ _).mpr fun i => ?_
  rcases (stage_iff _ _ _).mp hxy i with e | ⟨hi,hx,hy⟩
  · exact Or.inl e
  · exact Or.inr ⟨hi.trans_le h,hx.trans_le h,hy.trans_le h⟩

theorem measurable_stage (n : ℕ) :
    MeasurableSet {p : B × B | stage n p.1 p.2} := by
  have hm : Measurable (code n) := measurable_pi_iff.mpr fun i =>
    (measurable_of_countable (fun a : ℕ => if i < n ∧ a < n then 0 else a + 1)).comp
      (measurable_pi_apply i)
  exact measurableSet_eq_fun (hm.comp measurable_fst) (hm.comp measurable_snd)

theorem finite_stage (n : ℕ) (x : B) : {y | stage n x y}.Finite := by
  let index (y : {y | stage n x y}) (i : Fin n) : Fin (n+1) :=
    ⟨min (y.val i) n, Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hinj : Injective index := by
    intro a b h
    have e : stage n a.val b.val := (stage n).trans ((stage n).symm a.property) b.property
    apply Subtype.ext
    funext i
    rcases (stage_iff _ _ _).mp e i with eq | ⟨hi,ha,hb⟩
    · exact eq
    · have he : min (a.val i) n = min (b.val i) n :=
        congrArg Fin.val (congrFun h ⟨i,hi⟩)
      simpa only [min_eq_left ha.le, min_eq_left hb.le] using he
  let : Finite {y | stage n x y} := Finite.of_injective index hinj
  exact Set.toFinite _

theorem exhaust (x y : B) : eventual x y ↔ ∃ n, stage n x y := by
  constructor
  · rintro ⟨k,hk⟩
    let n := k + (Finset.range k).sup x + (Finset.range k).sup y + 1
    refine ⟨n, (stage_iff _ _ _).mpr fun i => ?_⟩
    by_cases hi : i < k
    · have hx := Finset.le_sup (f := x) (Finset.mem_range.mpr hi)
      have hy := Finset.le_sup (f := y) (Finset.mem_range.mpr hi)
      right
      unfold n
      omega
    · exact Or.inl (hk i (le_of_not_gt hi))
  · rintro ⟨n,hn⟩
    exact ⟨n, fun i hi => ((stage_iff _ _ _).mp hn i).resolve_right
      (fun h => (not_lt.mpr hi) h.1)⟩

end TailStage

open TailStage

theorem eventual_hyperfinite : DJK.Hyperfinite eventual :=
  ⟨stage, increasing, measurable_stage, finite_stage, exhaust⟩

theorem eventual_borel : MeasurableSet {p : B × B | eventual p.1 p.2} := by
  rw [show {p : B × B | eventual p.1 p.2} = ⋃ n, {p : B × B | stage n p.1 p.2} by
    ext p
    simp only [mem_ofPred_eq, mem_iUnion, exhaust]]
  exact MeasurableSet.iUnion measurable_stage

theorem eventual_countable (x : B) : {y | eventual x y}.Countable := by
  exact (Set.countable_iUnion fun n => (finite_stage n x).countable).mono fun y hy =>
    mem_iUnion.mpr ((exhaust x y).mp hy)

#print axioms eventual_hyperfinite
#print axioms eventual_borel
#print axioms eventual_countable
end InvariantsUniversality.DoubleLarge
