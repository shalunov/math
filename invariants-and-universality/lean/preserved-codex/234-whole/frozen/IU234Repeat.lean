import IU234BlockCounts

/-! Repetitions occur consecutively, including for k = 0 and k = j. -/
noncomputable section
open Set Filter Topology Function
namespace IU234.Placement

variable {k j : ℕ}

def rectangle (le : k ≤ j) :
    Fin (2^j) ≃ Fin (2^k) × Fin (2^(j-k)) :=
  (finCongr (show 2^j = 2^k * 2^(j-k) by rw [← pow_add, Nat.add_sub_of_le le])).trans
    finProdFinEquiv.symm

theorem rectangle_index (le : k ≤ j) (a : Fin (2^k)) (b : Fin (2^(j-k))) :
    ((rectangle le).symm (a,b)).val = b.val + 2^(j-k) * a.val :=
  finProdFinEquiv_apply_val (a,b)

def stretch (le : k ≤ j) (u : Word k) : Word j := fun i => u ((rectangle le) i).1

theorem stretch_at (le : k ≤ j) (u : Word k) (a : Fin (2^k)) (b : Fin (2^(j-k))) :
    stretch le u ((rectangle le).symm (a,b)) = u a := by
  simp only [stretch,Equiv.apply_symm_apply]

theorem stretch_inj (le : k ≤ j) : Injective (stretch le) := by
  intro u v h
  funext a
  let b : Fin (2^(j-k)) := ⟨0,by positivity⟩
  rw [← stretch_at le u a b, ← stretch_at le v a b, h]

theorem stretch_count (le : k ≤ j) (u v : Word k) :
    ((Finset.univ.filter fun i => stretch le u i ≠ stretch le v i).card : ℝ) =
      ((Finset.univ.filter fun a => u a ≠ v a).card : ℝ) * (2:ℝ)^(j-k) := by
  rw [← Finset.sum_boole, ← Finset.sum_boole]
  calc
    _ = ∑ p : Fin (2^k) × Fin (2^(j-k)), if u p.1 ≠ v p.1 then (1:ℝ) else 0 :=
      Fintype.sum_equiv (rectangle le) _ _ (fun _ => rfl)
    _ = _ := by
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : u i = v i <;> simp [hi]

theorem stretch_ratio (le : k ≤ j) (u v : Word k) :
    hamming j (stretch le u) (stretch le v) = hamming k u v := by
  unfold hamming
  rw [stretch_count, show (2:ℝ)^j = 2^k * 2^(j-k) by
    rw [← pow_add, Nat.add_sub_of_le le]]
  exact mul_div_mul_right _ _ (by positivity)

structure Layout (h : Tape → Tape) where
  slot : ℕ → ℕ
  ordered : StrictMono slot
  encode : ∀ k x, blocks (h x) (slot k) = stretch (ordered.id_le k) (blocks x k)
  idle : ∀ j, j ∉ range slot → ∀ x y, blocks (h x) j = blocks (h y) j

namespace Layout
variable {h : Tape → Tape} (p : Layout h)
include p

theorem injective : Injective h := by
  intro x y e
  funext n
  obtain ⟨k,i,rfl⟩ := to_word n
  have eq : blocks x k = blocks y k := by
    apply stretch_inj (p.ordered.id_le k)
    rw [← p.encode, ← p.encode, e]
  exact congrFun eq i

theorem slot_ratio (x y : Tape) (k : ℕ) :
    ratio (h x) (h y) (p.slot k) = ratio x y k := by
  unfold ratio
  rw [p.encode, p.encode, stretch_ratio]
  rfl

theorem idle_ratio (x y : Tape) (j : ℕ) (hj : j ∉ range p.slot) :
    ratio (h x) (h y) j = 0 := by
  unfold ratio hamming
  rw [p.idle j hj x y]
  simp

theorem reduction (x y : Tape) : Ed x y ↔ Ed (h x) (h y) := by
  rw [dyadic, dyadic]
  constructor
  · intro lim
    apply Metric.tendsto_nhds.mpr
    intro ε he
    obtain ⟨K,hK⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp lim ε he)
    filter_upwards [eventually_ge_atTop (p.slot K)] with j hj
    by_cases hr : j ∈ range p.slot
    · rcases hr with ⟨k,rfl⟩
      rw [p.slot_ratio]
      exact hK k (p.ordered.le_iff_le.mp hj)
    · rw [p.idle_ratio x y j hr, dist_self]
      exact he
  · intro lim
    simpa only [Function.comp_def,p.slot_ratio] using lim.comp p.ordered.tendsto_atTop

end Layout
end IU234.Placement
