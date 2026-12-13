module

public import Minkowski50.BlockLink
public import Minkowski50.ShortMin
public import Mathlib.Algebra.Order.Round

@[expose] public section

open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Inhomogeneous.Frame
open scoped Classical
variable {n r s t : ℕ}
variable {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
variable [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
set_option linter.unusedSectionVars false

variable {A : Mat n} {B : Mat r} {C : Mat s} {W : Matrix (Fin r) (Fin s) ℝ}

abbrev vecCol (v : Vec n) : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun i _ => v i

lemma col_mul (A : Mat n) (v : Vec n) : A * vecCol v = vecCol (A *ᵥ v) := by
  ext i j; rfl

lemma col_vol (v : Vec n) : vol (vecCol v) = squared v := by
  simp [vol, vecCol, Matrix.det_fin_one, Matrix.mul_apply,squared,_root_.sq]

lemma col_full {v : Vec n} (hv : v ≠ 0) : Full (vecCol v) := by
  rw [full_pos,col_vol]
  by_contra! h
  apply hv
  ext i
  have hi := sq_coord v i
  rw [Real.sqrt_eq_zero_of_nonpos h] at hi
  exact abs_nonpos_iff.mp hi

lemma Link.zact (h : Link A B C W) {x : Vec r} {y : Vec s} (hx : ZVec x) (hy : ZVec y) :
    ZVec (h.U *ᵥ Sum.elim x y) := by
  intro i
  choose a ha using h.uni.z i
  have hv : ∀ j, ∃ z : ℤ, Sum.elim x y j = z := by
    rintro (j|j)
    · exact hx j
    · exact hy j
  choose b hb using hv
  exact ⟨∑ j, a j*b j,by simp [Matrix.mulVec,dotProduct,ha,hb]⟩

lemma Link.length (h : Link A B C W) {x : Vec r} {y : Vec s} (hx : ZVec x) (hy : ZVec y)
    (hn : x ≠ 0 ∨ y ≠ 0) :
    short A ≤ squared (B *ᵥ x + W *ᵥ y) + squared (C *ᵥ y) := by
  rw [← h.sq]
  apply short_le A (h.zact hx hy)
  intro he
  have he' := h.uni.full (he.trans (Matrix.mulVec_zero h.U).symm)
  exact hn.elim (fun h => h (funext fun i => congrFun he' (Sum.inl i)))
    (fun h => h (funext fun i => congrFun he' (Sum.inr i)))

lemma one_len (D : Mat 1) (x : Vec 1) : squared (D *ᵥ x) = D.det^2 * x 0^2 := by
  simp [squared, Matrix.mulVec, dotProduct, Matrix.det_fin_one, mul_pow]

lemma one_lt {D : Mat 1} : short D ≤ D.det^2 := by
  have hz : ZVec (fun _ : Fin 1 => 1) := fun _ => ⟨1,by simp⟩
  simpa [one_len] using short_le D hz (by simp [funext_iff])

lemma one_eq (D : Mat 1) : short D = D.det^2 := by
  refine le_antisymm one_lt (short_ge (by decide) _ ?_)
  intro z hz hn
  obtain ⟨m,hm⟩ := hz 0
  have hm' : m ≠ 0 := by
    intro h
    apply hn
    ext i
    fin_cases i
    simpa [h] using hm
  have hi : (1:ℤ) ≤ m^2 := by nlinarith [sq_pos_of_ne_zero hm']
  rw [one_len,hm]
  exact le_mul_of_one_le_right (sq_nonneg _) (by exact_mod_cast hi)

lemma first_link (hs : 0 < s) (he : 1+s=n) (ha : A.det ≠ 0) :
    ∃ (D : Mat 1) (C : Mat s) (V : Matrix (Fin 1) (Fin s) ℝ) (_ : Link A D C V),
      D.det^2 = short A := by
  obtain ⟨z,hz,hn,hz'⟩ := shortest (by omega) ha
  obtain ⟨D,C,V,h,_,hl⟩ := split_pack ha (Y:=vecCol z) (fun i _ => hz i)
    (col_full hn) (by omega) he
  rw [col_mul,col_vol,← hz'] at hl
  refine ⟨D,C,V,h,le_antisymm hl ?_⟩
  have ht : ZVec (fun _ : Fin 1 => 1) := fun _ => ⟨1,by simp⟩
  have hf := h.length ht zzero (Or.inl (by simp [funext_iff]))
  rw [Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero, one_len] at hf
  simpa [squared] using hf

end Inhomogeneous.Frame
end
