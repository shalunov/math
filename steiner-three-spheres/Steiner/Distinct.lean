module
public import Steiner.Balls
public import Steiner.Crossing

@[expose] public section

open scoped RealInnerProductSpace
open Set
noncomputable section
namespace Steiner


theorem Census.transport {X : Type} {P R : X → Prop} {g h : Prop} (q : Census P g)
    (f : X → X) (hf : Function.Involutive f) (he : ∀ x, R x ↔ P (f x)) (e : h ↔ g) :
    Census R h := by
  constructor
  · rw [e, ← q.exists_iff]
    constructor
    · rintro ⟨x,hx⟩; exact ⟨f x, (he x).mp hx⟩
    · rintro ⟨x,hx⟩; exact ⟨f x, (he _).mpr (by rw [hf]; exact hx)⟩
  · exact fun x y hx hy => hf.injective (q.unique _ _ ((he _).mp hx) ((he _).mp hy))

namespace Frame

variable (T : Frame)

def distinct (i j k : I) := Tri (T.A i) (T.A j) (T.A k) (T.c i j) (T.c i k) (T.c j k)

def permitted (i j k : I) : Prop := 0 < T.δ i j ∧ 0 < T.δ i k ∧ 0 < T.δ j k

theorem base_census {i j k : I} (e : T.c i k < 1) (f : T.c j k < 1) :
    Census (T.distinct i j k) (T.permitted i j k) :=
  tri_census (T.A_gt _) (T.A_gt _) (T.A_gt _) e f

theorem three_corners {i j k : I} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    Census (T.distinct i j k) (T.permitted i j k) := by
  by_cases e : T.c i k < 1
  · by_cases f : T.c j k < 1
    · exact T.base_census e f
    have a := T.matching jk ij.symm ik.symm (le_of_not_gt f)
    have b : T.c k i < 1 := by rw [T.c_sym]; exact e
    apply (T.base_census b a).transport (fun p => (p.2.2,p.2.1,p.1)) (by intro p; rfl)
    · rintro ⟨x,y,z⟩
      simp only [distinct, Tri, T.c_sym k j, T.c_sym k i, T.c_sym j i,
        Q_swap (T.A k) (T.A j), Q_swap (T.A k) (T.A i), Q_swap (T.A j) (T.A i)]
      tauto
    · unfold permitted
      rw [T.δ_sym k j, T.δ_sym k i, T.δ_sym j i]
      tauto
  have a := T.matching ik ij jk.symm (le_of_not_gt e)
  have b : T.c k j < 1 := by
    apply T.matching ik.symm jk.symm ij
    rw [T.c_sym]; exact le_of_not_gt e
  apply (T.base_census a b).transport (fun p => (p.1,p.2.2,p.2.1)) (by intro p; rfl)
  · rintro ⟨x,y,z⟩
    simp only [distinct, Tri, T.c_sym k j, Q_swap (T.A k) (T.A j)]
    tauto
  · unfold permitted
    rw [T.δ_sym k j]
    tauto

end Frame
end Steiner
