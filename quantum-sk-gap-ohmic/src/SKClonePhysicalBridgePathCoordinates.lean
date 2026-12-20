module
public import SKClonePhysicalBridgeStepDensity

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro WardSpectral Finset
open scoped ENNReal NNReal Classical BigOperators
namespace SK

def cloneBridgeWhite (n : ℕ) : Measure (Fin n→ℝ) :=
  Measure.pi (fun _=>gaussianReal 0 1)

instance cloneBridgeWhite_prob (n : ℕ) : IsProbabilityMeasure (cloneBridgeWhite n) := by
  unfold cloneBridgeWhite
  infer_instance

/-- The actual scalar path driven by the independent normalized mesh
increments, with actual left initial field x and width r. -/
def cloneBridgePosition (r x : ℝ) {n : ℕ} (p : Fin n→ℝ) (i : ℕ) : ℝ :=
  x+r*(∑ j : Fin n,if j.val < i then p j else 0)

theorem clone_bridge_position_measurable (r : ℝ) (n i : ℕ) :
    Measurable (fun a : ℝ×(Fin n→ℝ)=>cloneBridgePosition r a.1 a.2 i) := by
  unfold cloneBridgePosition
  refine measurable_fst.add (measurable_const.mul (Finset.measurable_fun_sum _ ?_))
  intro j _
  by_cases h : j.val < i
  · simp only [h,if_true]
    change Measurable ((fun f : Fin n→ℝ=>f j) ∘ Prod.snd)
    exact (measurable_pi_apply j).comp measurable_snd
  · simp only [h,if_false]
    exact measurable_const

theorem clone_bridge_position_zero {n : ℕ} (r x : ℝ) (p : Fin n→ℝ) :
    cloneBridgePosition r x p 0=x := by simp [cloneBridgePosition]

theorem clone_bridge_position_head {n : ℕ} (r x : ℝ) (p : Fin (n+1)→ℝ) (i : ℕ) :
    cloneBridgePosition r x p (i+1)=cloneBridgePosition r (x+r*p 0) (fun j : Fin n=>p j.succ) i := by
  unfold cloneBridgePosition
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero,Nat.zero_lt_succ,if_true,Fin.val_succ,Nat.succ_lt_succ_iff]
  ring

theorem clone_bridge_white_head_split (n : ℕ) :
    MeasurePreserving (fun p : ℝ×(Fin n→ℝ)=>Fin.cons p.1 p.2)
      ((gaussianReal 0 1).prod (cloneBridgeWhite n)) (cloneBridgeWhite (n+1)) := by
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1)=>gaussianReal 0 1) 0).symm
  unfold cloneBridgeWhite
  convert h using 1
  funext p j
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply]
  refine Fin.cases ?_ (fun i=>?_) j
  · simp
  · simp

def cloneBridgeRawExponent (F : ℝ→ℝ) (r : ℝ) :
    (n : ℕ)→(ℕ→ℝ)→ℝ→(Fin n→ℝ)→ℝ
  | 0,_,_,_ => 0
  | n+1,w,x,p =>
    let G := heatTower (shiftSeq w) (fun _=>r) n F
    let y := x+r*p 0
    w 0*(G y-massStep (w 0) r G x)+
      cloneBridgeRawExponent F r n (shiftSeq w) y (fun i=>p i.succ)

theorem clone_bridge_raw_exponent_measurable {F : ℝ→ℝ} {C : ℝ} (hF : controlledLog C F)
    (r : ℝ) (n : ℕ) (w : ℕ→ℝ) (hw : ∀ i,0≤w i) :
    Measurable (Function.uncurry (cloneBridgeRawExponent F r n w)) := by
  induction n generalizing w with
  | zero => exact measurable_const
  | succ n ih =>
    let G := heatTower (shiftSeq w) (fun _=>r) n F
    obtain ⟨D,hG⟩ := heat_tree_control (w:=shiftSeq w) n (fun _=>r) hF (fun i=>hw (i+1))
    have hS := heat_step_bound hG r (hw 0)
    let y := fun a : ℝ×(Fin (n+1)→ℝ)=>a.1+r*a.2 0
    let p := fun a : ℝ×(Fin (n+1)→ℝ)=>(fun i : Fin n=>a.2 i.succ)
    have hy : Measurable y := by unfold y; fun_prop
    have hp : Measurable p := by unfold p; fun_prop
    change Measurable (fun a : ℝ×(Fin (n+1)→ℝ)=>w 0*(G (y a)-massStep (w 0) r G a.1)+
      cloneBridgeRawExponent F r n (shiftSeq w) (y a) (p a))
    exact (measurable_const.mul ((hG.1.comp hy).sub (hS.1.comp measurable_fst))).add
      ((ih (shiftSeq w) (fun i=>hw (i+1))).comp (hy.prodMk hp))

private theorem clone_bridge_shift_suffix (F : ℝ→ℝ) (r : ℝ) (n i : ℕ) (w : ℕ→ℝ) :
    suffix F (shiftSeq w) r n i = suffix F w r (n+1) (i+1) := by
  unfold suffix shiftSeq
  rw [Nat.succ_sub_succ_eq_sub]
  simp only [Nat.add_assoc]

/-- The exact raw exponent is the original sum of heat log ratios
on the same tape, not a new Gaussian law. -/
theorem clone_bridge_raw_exponent_finite_sum (F : ℝ→ℝ) (r : ℝ) (n : ℕ) (w : ℕ→ℝ)
    (x : ℝ) (p : Fin n→ℝ) :
    cloneBridgeRawExponent F r n w x p =
      ∑ i∈range n,w i*(suffix F w r n (i+1) (cloneBridgePosition r x p (i+1))-
        suffix F w r n i (cloneBridgePosition r x p i)) := by
  induction n generalizing w x with
  | zero => simp [cloneBridgeRawExponent]
  | succ n ih =>
    rw [Finset.sum_range_succ']
    unfold cloneBridgeRawExponent
    simp only [clone_bridge_position_zero,clone_bridge_position_head]
    rw [ih]
    have zz : suffix F w r (n+1) 1=heatTower (shiftSeq w) (fun _=>r) n F := by
      simp only [suffix,Nat.add_sub_cancel]
      rfl
    simp only [zz,clone_bridge_shift_suffix,shiftSeq]
    rw [suffix_step F w r (show 0<n+1 by omega),zz]
    ring

/-- Multiplying the original heat densities and dividing by the
actual physical terminal partition preserves the exact terminal
LEFT weight, as in the printed Brownian-bridge formula. -/
theorem clone_bridge_raw_normalizer_cancels (F : ℝ→ℝ) (r : ℝ) (n : ℕ)
    (w : ℕ→ℝ) (x : ℝ) (p : Fin (n+1)→ℝ) :
    let G := fun i=>suffix F w r (n+1) i (cloneBridgePosition r x p i)
    Real.exp (cloneBridgeRawExponent F r (n+1) w x p)/Real.exp (F (cloneBridgePosition r x p (n+1))) =
      Real.exp (-w 0*G 0)*Real.exp (-(1-w n)*G (n+1)-
        ∑ i∈range n,(w (i+1)-w i)*G (i+1)) := by
  intro G
  rw [clone_bridge_raw_exponent_finite_sum,Real.exp_sum]
  have e : G (n+1)=F (cloneBridgePosition r x p (n+1)) := by simp [G,suffix,heatTower]
  rw [← e]
  exact clone_step_bridge_density_product w G n

end SK
end
end
#print axioms SK.clone_bridge_position_measurable
#print axioms SK.clone_bridge_white_head_split
#print axioms SK.clone_bridge_raw_exponent_measurable
#print axioms SK.clone_bridge_raw_exponent_finite_sum
#print axioms SK.clone_bridge_raw_normalizer_cancels
