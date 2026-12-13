module

public import Minkowski50.StableCompact
public import Minkowski50.OrbitFinish
public import Minkowski50.Distortion
public import Minkowski50.TorAct

@[expose] public section

open MeasureTheory Matrix
namespace Inhomogeneous
namespace Frame
variable {n : ℕ}

lemma reduction (hn : 0 < n) (a : ℝ) :
    ∃ b, ∀ A ∈ Window n a, ∃ B ∈ Boxed n b ∩ Window n a, M A ≤ M B := by
  obtain ⟨_,b,_,_,hh⟩ := mahler hn (a:=1) (D:=1) (by norm_num) (by norm_num)
  refine ⟨b,?_⟩
  rintro A ⟨ha,hc⟩
  obtain ⟨_,U,hu,hw⟩ := hh A (det_abs_ne ha.1) ((stable_lower ha).short hn)
    (by rw [←sq_abs,ha.1,one_pow])
  exact ⟨A*U, ⟨hw.boxed, stable_rebase ha hu,hc.trans (dual_short_rebase hn hu A)⟩,
    M_rebase hu _ _ rfl⟩

theorem optimal_basis (hn : 0 < n) (a : ℝ) (he : (Window n a).Nonempty) :
    ∃ B ∈ Window n a, ∀ A ∈ Window n a, M A ≤ M B := by
  obtain ⟨b,hb⟩ := reduction hn a
  obtain ⟨A,hA⟩ := he
  obtain ⟨A',hA',_⟩ := hb A hA
  have hm : UpperSemicontinuousOn M (Boxed n b ∩ Window n a) :=
    fun X hx => (M_upper (det_abs_ne hx.2.1.1)).upperSemicontinuousWithinAt _
  obtain ⟨B,hB,hmax⟩ := hm.exists_isMaxOn ⟨A',hA'⟩
    ((boxed_compact n b).inter_right (window_closed hn a))
  refine ⟨B,hB.2,?_⟩
  intro X hX
  obtain ⟨Y,hY,hle⟩ := hb X hX
  exact hle.trans (hmax hY)

theorem compact : CompactInput := by
  rintro d hd _ c m e ⟨A,hA,rfl,_,_⟩
  obtain ⟨B,⟨hB,hc⟩,hmax⟩ := optimal_basis (show 0 < d by omega) (short (dual A))
    ⟨A,hA,le_rfl⟩
  refine ⟨_,_,Cubic B,⟨B,hB,rfl,rfl,Iff.rfl⟩,hc,?_⟩
  rintro _ _ _ ⟨X,hX,rfl,rfl,_⟩ hx
  linarith [hmax X ⟨hX,hx⟩]
end Frame

theorem product50_of_step (h : StepInput) :
    ∀ (n : ℕ), 1 ≤ n → n ≤ 50 → ∀ (A : Matrix (Fin n) (Fin n) ℝ), A.det ≠ 0 →
    ∀ c : Fin n → ℝ, ∃ x : Fin n → ℤ,
      ∏ i, |(∑ j, A i j * (x j : ℝ)) - c i| ≤ |A.det| / 2 ^ n :=
  product50_of_geometric_step Frame.compact h
end Inhomogeneous
