import IU1077RailDiameter
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Spin.Marking
noncomputable section
open Function Subgroup Set

variable {G : Type} [Group G] {W : Alphabet G} {δ m : ℕ} {t : G} (A : Marking W δ m t)

open Alphabet
variable {E : Type} [Group E] {f : G →* E} {V : Alphabet E}
  (pr : W.Projects V f) (ft : f t = 1) (hm : 0 < m)

def shade := 65*A.D + 8*δ + 4*A.D*m

theorem rail_bend {a p x y : G} {k : ℕ} (hx : A.near a x)
    (hy : A.near a y) (h : W.Bend p x y k) :
    W.d p (A.post a p) ≤ 45*A.D + k := by
  obtain ⟨u,hu,lu⟩ := hx
  obtain ⟨v,hv,lv⟩ := hy
  have r := A.post_gate a p hu
  have s := A.post_gate a p hv
  have j := W.d_triangle x u v
  have j' := W.d_triangle x v y
  rw [W.d_symm v y] at j'
  have l := W.d_triangle u (A.post a p) v
  rw [W.d_symm u (A.post a p)] at l
  have h₁ := W.d_triangle p x u
  have h₂ := W.d_triangle p y v
  rw [W.d_symm p x] at h₁
  rw [W.d_symm p y] at h₂
  unfold Bend at h
  omega

include pr ft hm in
theorem shadow {x y p : G} {k : ℕ} (h : A.spanGap x y)
    (b : W.Bend p x y k) (hk : k ≤ 8*δ) :
    V.d (f x) (f p) ≤ A.shade ∧ V.d (f y) (f p) ≤ A.shade := by
  obtain ⟨a,hx,hy⟩ := h
  have l := A.rail_bend hx hy b
  let r := A.post a p
  have d := project_le pr p r
  rw [V.d_symm] at d
  have s (z : G) (hz : A.near a z) : V.d (f z) (f p) ≤ A.shade := by
    obtain ⟨u,hu,lu⟩ := hz
    have j := project_le pr z u
    have k := A.rail_image pr ft hm a u r hu (A.post_mem ..)
    have n := V.d_triangle (f z) (f u) (f r)
    have v := V.d_triangle (f z) (f r) (f p)
    change W.d p r ≤ _ at l
    unfold shade
    omega
  exact ⟨s x hx,s y hy⟩

end
end IU1077.Spin.Marking
