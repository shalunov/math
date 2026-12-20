module
public import SKRChoice

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {Γ β a b t s u v y q : ℝ} {X D : Kern}
variable {hb : 0 < β} {w : GridSpace β}
variable {P T : Type} [MeasurableSpace P] [MeasurableSpace T]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1100000
open scoped BoundedContinuousFunction
open ScalarCascade
variable {hg : 0 ≤ Γ} {N : ℕ → ℕ} {i : ∀ k, Fin (N k)} {ρ : ProbabilityMeasure CloneRetained}
variable {ν : ProbabilityMeasure (GridSpace β)}
variable {d m n : ℕ}

variable {x : CloneRetained} {j a : ℕ} {p : ℕ → ℕ}

def splitPanel (hb : 0 < β) (D : Kern) (s : ℝ) (d : ℕ) : PinPanel d :=
  fun p => if p.1 = p.2 then D else s • probeMark hb 0

abbrev physicalSplit (hb : 0 < β) (x : CloneRetained) (j d : ℕ) :=
  splitPanel hb (x.1 (j,j)) (cloneActualDualRadius hb x j) d

def hitScan (hb : 0 < β) (j d : ℕ) (n : ℕ) : FullBlocks → Fin d ↪ ℕ :=
  (tuple_scan hb j d (pinError n)).choose

theorem hit_scan_measurable (hb : 0 < β) (j d n : ℕ) (r : Fin d ↪ ℕ) :
    MeasurableSet {A | hitScan hb j d n A = r} :=
  (tuple_scan hb j d (pinError n)).choose_spec.1 r

theorem hit_near (h : dualRegular hb x j) (r : markedNeighbors hb x j) (d n : ℕ) :
    nearTuple hb x j (pinError n) (hitScan hb j d n x.1) :=
  (tuple_scan hb j d (pinError n)).choose_spec.2 x (nearby_tuples h r _ (pinError_pos n) d)

theorem pin_close {Y : Type} [MetricSpace Y] {y : Y} {v : ℕ → Y}
    (h : ∀ n, dist (v n) y < pinError n) : Tendsto v atTop (𝓝 y) := by
  apply Metric.tendsto_nhds.mpr
  intro ε l
  filter_upwards [pinError_limit.eventually (gt_mem_nhds l)] with n hn
  exact (h n).trans hn

theorem hits_converge (g : retainedGood Γ hb ρ x) (h : dualRegular hb x j)
    (r : markedNeighbors hb x j) (d : ℕ) :
    Tendsto (fun n => panelRead (hitScan hb j d n x.1) x.1) atTop (𝓝 (physicalSplit hb x j d)) := by
  apply tendsto_pi_nhds.mpr
  rintro ⟨a,b⟩
  change Tendsto _ _ (𝓝 (if a = b then x.1 (j,j) else _))
  split
  next k =>
    subst b
    exact pin_close fun n => ((hit_near h r d n).1 a).2.1
  next k =>
    let u := fun n => hitScan hb j d n x.1
    have z : Tendsto (fun n => cloneRetainedScalar hb x (u n a) (u n b)) atTop
        (𝓝 (cloneActualDualRadius hb x j)) :=
      pin_close fun n => (hit_near h r d n).2 a b k
    apply (z.smul (tendsto_const_nhds (x:=probeMark hb 0))).congr
    exact fun n => (g.2.1 _ _ ((u n).injective.ne k)).symm

theorem hits_radius (h : dualRegular hb x j) (r : markedNeighbors hb x j) (a : Fin d) :
    let u := fun n => hitScan hb j d n x.1 a
    Tendsto (fun n => cloneActualDualRadius hb x j + cloneActualDualRadius hb x (u n)
      - 2 * cloneRetainedScalar hb x j (u n)) atTop (𝓝 0) := by
  intro u
  let s := cloneActualDualRadius hb x j
  have a₁ : Tendsto (fun n => cloneActualDualRadius hb x (u n)) atTop (𝓝 s) :=
    pin_close fun n => ((hit_near h r d n).1 a).2.2.1
  have a₂ : Tendsto (fun n => cloneRetainedScalar hb x j (u n)) atTop (𝓝 s) :=
    pin_close fun n => ((hit_near h r d n).1 a).2.2.2
  simpa only [show s+s-2*s=0 by ring] using (a₁.const_add s).sub (a₂.const_mul 2)

-- REPORTS
end SK
end
end
#check SK.hit_scan_measurable
#print axioms SK.hit_scan_measurable
#check SK.hit_near
#print axioms SK.hit_near
#check SK.pin_close
#print axioms SK.pin_close
#check SK.hits_converge
#print axioms SK.hits_converge
#check SK.hits_radius
#print axioms SK.hits_radius
