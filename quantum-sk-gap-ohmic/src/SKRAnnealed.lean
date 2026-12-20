module
public import SKRMany
public import SKCloneActualReplicaKernel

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

def insertBonds (x : Sample n × (Fin n → ℝ)) (p : Bond (n+1)) : ℝ :=
  if a : p.1.val < n then
    if b : p.2.val < n then x.1 (⟨_,a⟩,⟨_,b⟩) else x.2 ⟨_,a⟩ * Real.sqrt 2
  else 0

theorem insert_bonds_meas (n : ℕ) : Measurable (insertBonds (n:=n)) := by
  apply measurable_pi_lambda
  intro p
  unfold insertBonds
  split_ifs
  · exact (measurable_pi_apply _).comp measurable_fst
  · exact ((measurable_pi_apply _).comp measurable_snd).mul_const _
  · exact measurable_const

theorem bath_insert (x : Sample n × (Fin n → ℝ)) : bathBonds (insertBonds x) = x.1 := by
  funext p
  simp [bathBonds,insertBonds]

theorem fresh_insert (x : Sample n × (Fin n → ℝ)) : freshRow (insertBonds x) = x.2 := by
  funext i
  simp [freshRow,insertBonds,lastSpin,mul_div_cancel_right₀ _ (by positivity : Real.sqrt 2 ≠ 0)]

theorem successor_measurable (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    {F : (Fin m → Rail (n+1)) → ℝ} (f : Measurable F) :
    Measurable (fun x : Sample n × (Fin n → ℝ) => jointSuccessor Γ β x.1 x.2 F) := by
  let κ := cloneActualMarkedReplicasKernel (n:=n+1) (Fin m) hg hb 0 0
  have a := (((f.comp (read_many_meas m (rail_m (n:=n+1) β))).stronglyMeasurable.integral_kernel
    (κ:=κ)).measurable).comp (insert_bonds_meas n)
  convert a using 1
  funext x
  symm
  change (∫ p, F (readMany m (rail β) p) ∂iidPaths (clonePanelMarked Γ β 0 0 (insertBonds x)) m) = _
  rw [clone_marked_zero_exact hg hb,replica_successor hg hb hn _ f,bath_insert,fresh_insert]

theorem annealed_successor (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    {F : (Fin m → Rail (n+1)) → ℝ} (f : Measurable F) :
    (∫ g : Sample (n+1), ∫ p, F (readMany m (rail β) p)
      ∂iidPaths (gibbsLoops (energy g) Γ β) m ∂disorder (n+1)) =
    ∫ x, jointSuccessor Γ β x.1 x.2 F
      ∂(disorder n).prod (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) := by
  rw [← joint_deletion_law n,
    integral_map ((old_meas n).prodMk (fresh_meas n)).aemeasurable
      (successor_measurable hg hb hn f).aestronglyMeasurable]
  exact integral_congr_ae (.of_forall fun g => replica_successor hg hb hn g f)

-- REPORTS
end SK
end
end
#check SK.insert_bonds_meas
#print axioms SK.insert_bonds_meas
#check SK.bath_insert
#print axioms SK.bath_insert
#check SK.fresh_insert
#print axioms SK.fresh_insert
#check SK.successor_measurable
#print axioms SK.successor_measurable
#check SK.annealed_successor
#print axioms SK.annealed_successor
