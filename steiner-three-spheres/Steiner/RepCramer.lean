module
public import Steiner.Cramer

@[expose] public section

open scoped RealInnerProductSpace
namespace Steiner.Density
noncomputable section

abbrev Rep3 (x : Three ℝ) (v : Three R) := ∀ j, Rep (x j) (v j)

variable {a b c : Three ℝ} {u v w : Three R}

lemma mulRep (ha : Rep3 a u) (hb : Rep3 b v) :
    Rep (mul3 a b) (mul3 u v) :=
  (((ha 0).mul (hb 0)).add ((ha 1).mul (hb 1))).add ((ha 2).mul (hb 2))

lemma crossRep (ha : Rep3 a u) (hb : Rep3 b v) :
    Rep3 (cross a b) (cross u v) := by
  intro j
  fin_cases j
  · exact ((ha 1).mul (hb 2)).sub ((ha 2).mul (hb 1))
  · exact ((ha 2).mul (hb 0)).sub ((ha 0).mul (hb 2))
  exact ((ha 0).mul (hb 1)).sub ((ha 1).mul (hb 0))

lemma topRep (ha : Rep3 a u) (hb : Rep3 b v) (hc : Rep3 c w) :
    Rep3 (top a b c) (top u v w) := fun j =>
  ((crossRep hb hc j).add (crossRep hc ha j)).add (crossRep ha hb j)

lemma detRep (ha : Rep3 a u) (hb : Rep3 b v) (hc : Rep3 c w) :
    Rep (det a b c) (det u v w) :=
  mulRep ha (crossRep hb hc)

def invDet : I → R := ![2,207,2,207]

lemma invData : ∀ i : I,
    det (nr (j1 i)) (nr (j2 i)) (nr (j3 i)) * invDet i = 1 ∧
    ∀ j, top (nr (j1 i)) (nr (j2 i)) (nr (j3 i)) j * invDet i = vr i j := by decide

lemma vertexRep {n : I → V} (hn : ∀ i, VRep (n i) (nr i)) (i : I) :
    VRep (vertex n i) (vr i) := by
  obtain ⟨hd,ht⟩ := invData i
  intro j
  unfold vertex solve
  rw [vi,← ht]
  exact (topRep (hn (j1 i)) (hn (j2 i)) (hn (j3 i)) j).div
    (detRep (hn (j1 i)) (hn (j2 i)) (hn (j3 i))) hd

/-- Clear denominators while retaining both finite-field specializations. -/
theorem commonDen {F : Type*} [Fintype F] (a : F → ℝ) (r : F → R)
    (h : ∀ i, Rep (a i) (r i)) :
    ∃ (d : ℤ) (v : F → ℤ), (d:R) = 1 ∧ (∀ i, (v i:R) = r i) ∧ ∀ i, a i*d = v i := by
  classical
  unfold Rep at h
  choose p q hp hq he using h
  refine ⟨∏ i, q i,fun i => p i * ∏ j ∈ Finset.univ.erase i,q j,?_,?_,?_⟩
  · simp [hq]
  · intro i; simp [hp,hq]
  intro i
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  rw [Int.cast_mul,Int.cast_mul,← mul_assoc,he]

end
end Steiner.Density
