import IU1077HexagonCut
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Alphabet
noncomputable section
open Function Subgroup Set

variable {G : Type} [Group G] (W : Alphabet G) {w : G} {C δ : ℕ}
    (hh : W.FourPoint δ) (line : W.LinearAxis w C)

def Bends (K : ℕ) : Prop := ∀ x y z p, W.d x p + W.d p y = W.d x y →
  W.Bend p y z K ∨ W.Bend p z x K

theorem bends_four {K : ℕ} (bend : W.Bends K) : W.FourPoint (K+1) := by
  intro x y z t
  have h := W.d_triangle x y z
  have h' := W.d_triangle y x z
  rw [W.d_symm y x] at h'
  have g := W.d_triangle x z y
  rw [W.d_symm z y] at g
  let i := (W.d x y + W.d x z - W.d y z)/2
  obtain ⟨p,hp,hq⟩ := W.geodesic x y i (W.d x y - i) (by unfold i; omega)
  have e : W.d x p + W.d p y = W.d x y := by unfold i at *; omega
  have b := bend _ _ z _ e
  have c := bend _ _ t _ e
  have m := W.d_triangle z p t
  rw [W.d_symm p t] at m
  unfold Bend at b c
  rw [W.d_symm z x,W.d_symm y p] at b
  rw [W.d_symm t x,W.d_symm y p] at c
  unfold i at hp hq
  omega

end
end IU1077.Alphabet
