import IUHaydonLimit
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! At a limit stage, continuous functions of one coordinate form a dense
real subalgebra. Compare Koszmider–Silber, Lemma 15. -/

open Set
namespace Haydon
noncomputable section

variable {ι : Type} [LinearOrder ι] {K : ι → Type} [∀ i, TopologicalSpace (K i)]
    (p : ∀ i j : ι, i ≤ j → C(K j, K i))

def Factors (f : C(Limit p, ℝ)) (i : ι) (g : C(K i, ℝ)) : Prop :=
  ∀ x, f x = g (proj p i x)

theorem Factors.later {f : C(Limit p, ℝ)} {i j : ι} {g : C(K i, ℝ)}
    (h : Factors p f i g) (e : i ≤ j) : Factors p f j (g.comp (p i j e)) := by
  intro x
  change f x = g (p i j e (x.val j))
  rw [x.property i j e]
  exact h x

variable [Nonempty ι]

def cylinders : Subalgebra ℝ C(Limit p, ℝ) where
  carrier := {f | ∃ i g, Factors p f i g}
  algebraMap_mem' r := ⟨Classical.arbitrary ι, ContinuousMap.const _ r, fun _ => rfl⟩
  add_mem' := by
    rintro a b ⟨i, g, hg⟩ ⟨j, f, hf⟩
    have hi := hg.later p (le_max_left i j)
    have hj := hf.later p (le_max_right i j)
    exact ⟨max i j, g.comp (p i _ (le_max_left i j)) + f.comp (p j _ (le_max_right i j)),
      fun x => congrArg₂ (· + ·) (hi x) (hj x)⟩
  mul_mem' := by
    rintro a b ⟨i, g, hg⟩ ⟨j, f, hf⟩
    have hi := hg.later p (le_max_left i j)
    have hj := hf.later p (le_max_right i j)
    exact ⟨max i j, g.comp (p i _ (le_max_left i j)) * f.comp (p j _ (le_max_right i j)),
      fun x => congrArg₂ (· * ·) (hi x) (hj x)⟩
  zero_mem' := ⟨Classical.arbitrary ι, 0, fun _ => rfl⟩
  one_mem' := ⟨Classical.arbitrary ι, 1, fun _ => rfl⟩

variable [∀ i, T2Space (K i)] [∀ i, CompactSpace (K i)]

theorem cylinders_dense : Dense (↑(cylinders p) : Set C(Limit p, ℝ)) := by
  have sep : (cylinders p).SeparatesPoints := by
    intro x y hxy
    obtain ⟨i,hi⟩ : ∃ i, proj p i x ≠ proj p i y := by
      by_contra! he
      exact hxy (Subtype.ext (funext he))
    obtain ⟨g, gx, gy, _⟩ := exists_continuous_zero_one_of_isClosed
      (isClosed_singleton (x := proj p i x)) (isClosed_singleton (x := proj p i y))
      (disjoint_singleton.mpr hi)
    refine ⟨_, ⟨g.comp (proj p i), ⟨i, g, fun _ => rfl⟩, rfl⟩, ?_⟩
    change g (proj p i x) ≠ g (proj p i y)
    rw [gx (mem_singleton _), gy (mem_singleton _)]
    exact zero_ne_one
  rw [dense_iff_closure_eq, ← Subalgebra.topologicalClosure_coe,
    ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints _ sep]
  rfl

#print axioms cylinders_dense
end
end Haydon
