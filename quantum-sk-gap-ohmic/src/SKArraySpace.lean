module
public import SKMatchedResponse

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X D : Kern}

abbrev ReplicaTape := (ℕ × ℕ) → ↥Band
abbrev ReplicaPanel (m : ℕ) := (Fin m × Fin m) → ↥Band

def pairRead (x : ReplicaTape) (i j : ℕ) : ℝ := (x (i,j)).val

def subPanel (f : Fin m → ℕ) (x : ReplicaTape) : ReplicaPanel m :=
  fun z => x (f z.1,f z.2)

def firstPanel (m : ℕ) := subPanel (m:=m) Fin.val

def overlapPanel (β : ℝ) (x : Fin m → History n) : ReplicaPanel m :=
  fun z => ⟨staticCoord β (x z.1,x z.2), abs_le.mp (static_abs ..)⟩

def overlapTape (β : ℝ) (x : Fin m → History n) : ReplicaTape :=
  fun z => if h : z.1 < m ∧ z.2 < m then
    overlapPanel β x (⟨z.1,h.1⟩,⟨z.2,h.2⟩) else ⟨0,by constructor <;> norm_num⟩

@[fun_prop]
theorem pair_read_cont (i j : ℕ) : Continuous (fun x => pairRead x i j) :=
  continuous_subtype_val.comp (continuous_apply _)

@[fun_prop]
theorem sub_panel_cont (f : Fin m → ℕ) : Continuous (subPanel f) :=
  continuous_pi fun _ => continuous_apply _

@[fun_prop]
theorem first_panel_cont (m : ℕ) : Continuous (firstPanel m) :=
  sub_panel_cont _

theorem overlap_panel_meas (β : ℝ) (m n : ℕ) :
    Measurable (overlapPanel (n:=n) (m:=m) β) := by
  apply measurable_pi_lambda
  intro z
  have t : Measurable (fun x : Fin m → History n => (x z.1,x z.2)) := by fun_prop
  exact ((static_tame β n).1.comp t).subtype_mk

theorem overlap_tape_meas (β : ℝ) (m n : ℕ) :
    Measurable (overlapTape (n:=n) (m:=m) β) := by
  apply measurable_pi_lambda
  intro z
  unfold overlapTape
  split
  · exact (measurable_pi_apply _).comp (overlap_panel_meas β m n)
  exact measurable_const

theorem read_sample (f : Fin k → ℕ) (h : ∀ i, f i < m) (x : Fin m → History n) (β : ℝ) :
    subPanel f (overlapTape β x) = overlapPanel β (fun i => x ⟨f i,h i⟩) := by
  funext z
  simp only [subPanel,overlapTape,dif_pos (And.intro (h z.1) (h z.2)),overlapPanel]

-- REPORTS
end SK
end
end
#check SK.pair_read_cont
#print axioms SK.pair_read_cont
#check SK.sub_panel_cont
#print axioms SK.sub_panel_cont
#check SK.first_panel_cont
#print axioms SK.first_panel_cont
#check SK.overlap_panel_meas
#print axioms SK.overlap_panel_meas
#check SK.overlap_tape_meas
#print axioms SK.overlap_tape_meas
#check SK.read_sample
#print axioms SK.read_sample
