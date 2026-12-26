import IU632RowChartStream

/-! One reduction and two fixed anchors work for both orders of the comparison. -/
namespace InvariantsUniversality.Chapter6.InternalJ
open IU823FO IU823FO.TraceP
noncomputable section
universe u
variable {M : Model.{u}} {w : Fn M}
set_option maxHeartbeats 600000

namespace RowChart

def constant (b : N M) : Real M := tape fun _ => b

private theorem bit_const (b i : N M) : bit (constant b) i = bool b :=
  (graph_exists (t := fun _ => b) (Num.const _)).bit_tape i

def slot (x : Real M) (i s : N M) := cp i (cp (bit x i) s)

private theorem projections (hw : Chain w) {x y : Real M} {i s : N M}
    (he : bit x i ≠ bit y i) (hs : s ≤ 1) :
    Reads w (slot x i s) 0 s (stream w 0 x) ∧
    Reads w (slot x i s) 1 s (stream w 0 y) ∧
    Reads w (slot x i s) 0 (flip s) (stream w 1 (constant 0)) ∧
    Reads w (slot x i s) 1 (flip s) (stream w 1 (constant 1)) := by
  have hbit : bit x i ≤ 1 := by
    rcases bit_cases x i with e|e <;> rw [e]
    · exact zle _
    · exact refl _
  have lt : cp (bit x i) s < last M := ltS.mpr (cp_mono hbit hs)
  have h := le_of_lt lt
  unfold Reads slot
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro j hj <;>
    rw [stream_at hw _ _ h hj, sample, ite_eq_right (ne_of_lt lt)]
  · rw [ite_eq_left rfl, lo_cp, hi_cp, ite_eq_left rfl]
  · rw [ite_eq_left rfl, lo_cp, hi_cp, ite_eq_right he.symm]
  · rw [ite_eq_right nz, hi_cp, bit_const, b0]
  · rw [ite_eq_right nz, hi_cp, bit_const, b1]

private theorem late {x y : Real M} (h : ¬ E0 x y) (n : N M) :
    ∃ i, n ≤ i ∧ bit x i ≠ bit y i :=
  Classical.byContradiction fun e => h ⟨n, fun i hi =>
    Classical.byContradiction fun w => e ⟨i, hi, w⟩⟩

theorem simultaneous (hw : Chain w) (x y : Real M) (h : ¬ E0 x y) :
    Matched w (four (stream w 0 x) (stream w 0 y) (stream w 1 (constant 0))
      (stream w 1 (constant 1))) ∧
    Matched w (four (stream w 1 (constant 0)) (stream w 1 (constant 1))
      (stream w 0 x) (stream w 0 y)) := by
  constructor
  · intro n
    obtain ⟨i, hi, he⟩ := late h n
    obtain ⟨hx, hy, hz, ht⟩ := projections hw he (zle 1)
    have eq : flip (0 : N M) = 1 := ite_eq_left rfl
    rw [eq] at hz ht
    refine ⟨index w (slot x i 0), ll hi (ll (cpL _ _) (index_ge hw _)), ?_⟩
    exact four_reads hw hx hy hz ht
  · intro n
    obtain ⟨i, hi, he⟩ := late h n
    obtain ⟨hx, hy, hz, ht⟩ := projections hw he (refl 1)
    have eq : flip (1 : N M) = 0 := ite_eq_right nz
    rw [eq] at hz ht
    refine ⟨index w (slot x i 1), ll hi (ll (cpL _ _) (index_ge hw _)), ?_⟩
    exact four_reads hw hz ht hx hy

end RowChart

theorem row_chart (hw : Chain w) :
    ∃ (X : Real M → Real M) (z t : Real M), Acts X ∧ Reduces X ∧
      ∀ x y, ¬ E0 x y → Matched w (four (X x) (X y) z t) ∧
        Matched w (four z t (X x) (X y)) :=
  ⟨RowChart.stream w 0, RowChart.stream w 1 (RowChart.constant 0),
    RowChart.stream w 1 (RowChart.constant 1), RowChart.stream_acts hw 0,
    RowChart.stream_reduces hw 0, RowChart.simultaneous hw⟩

end
end InvariantsUniversality.Chapter6.InternalJ
