module
public import SKFlipTail

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ}

open Matrix
variable (d : Cube n → ℝ) (Γ β : ℝ)
def triM (a b l m : ℝ) :=
  propM d l 0 a * (propM d m a b * propM d l b β)

theorem three_arcs (W : Window) {a b l m : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ β)
    (f : Flat Γ W 0 a l) (g : Flat Γ W a b m) (h : Flat Γ W b β l) (x y : Cube n) :
    Tendsto (tiltedSum d Γ β 0 x y W) atTop (𝓝 (triM d β a b l m x y)) := by
  let L := max |l| |m|
  have hl : |l| ≤ |L| := (le_max_left |l| |m|).trans (le_abs_self _)
  have hm : |m| ≤ |L| := (le_max_right |l| |m|).trans (le_abs_self _)
  have terminalE (z : Cube n) (k : ℕ) :
      ‖tiltedSum d Γ β β z y W (k+1) - (1 : Mat (Cube n)) z y‖ ≤
        tailD d L β 0 β (k+1) := by simp [count_terminal,Matrix.one_apply,tailD]
  obtain ⟨A,hA,eA⟩ := count_propagate d Γ β W hl y 1 le_rfl h le_rfl terminalE
  simp only [mul_one] at eA
  obtain ⟨B,hB,eB⟩ := count_propagate d Γ β W hm y (propM d l b β) hb g hA
    (fun z k => eA b (ha.trans hab) le_rfl hb z (k+1))
  obtain ⟨C,_,eC⟩ := count_propagate d Γ β W hl y (propM d m a b * propM d l b β)
    (hab.trans hb) f hB (fun z k => eB a ha le_rfl hab z (k+1))
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (tail_zero d L β C 0)
      (fun _ => norm_nonneg _) (eC 0 le_rfl le_rfl ha x))

theorem tri_trace (a b l m : ℝ) :
    trace (triM d β a b l m) =
    trace (energyExp (ham d l) (-((β-(b-a):ℝ):ℂ)) * energyExp (ham d m) (-((b-a:ℝ):ℂ))) := by
  rw [triM,←Matrix.mul_assoc,trace_mul_comm,←Matrix.mul_assoc,propM_energy,propM_energy,
    propM_energy,energy_join]
  push_cast
  ring_nf

-- REPORTS
end SK
end
end
#check SK.three_arcs
#print axioms SK.three_arcs
#check SK.tri_trace
#print axioms SK.tri_trace
