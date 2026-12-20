module
public import SKTBackward

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l b : ℕ} {Γ β γ p d a s t u v B C : ℝ} {X D : Kern}
variable {α : Measure ↥Band} {w r : ℕ → ℝ} {c : LeafCode m}
variable {I J P : Type} [Fintype I] [Fintype J] [MeasurableSpace P]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}
variable {F G : ℝ → ℝ}
variable {q : ℝ} {z : ↥Band} {hb : 0 < β}


def exchangeBit (x : Cube n) : Cube n := fun i => !(x i)

theorem bits_twice : Function.Involutive (exchangeBit (n:=n)) := by
  intro x
  funext i
  simp [exchangeBit]

theorem exchange_flip (x : Cube n) (i : Fin n) :
    exchangeBit (flip i x) = flip i (exchangeBit x) := by
  funext j
  by_cases h : j = i <;> simp [exchangeBit,Micro.flip,h]

theorem exchange_end (x : Cube n) (k : ℕ) (w : Tape n k) :
    finish (exchangeBit x) k w = exchangeBit (finish x k w) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [finish,finish,← exchange_flip]
    exact ih _ _

theorem bits_at (t : ℝ) (x : Cube n) (k : ℕ) (w : Tape n k) :
    pathAt t (exchangeBit x) k w = exchangeBit (pathAt t x k w) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [pathAt,pathAt,← exchange_flip,apply_ite exchangeBit,ih]

theorem exchange_weight (Γ β t : ℝ) (x : Cube n) (k : ℕ) (w : Tape n k) :
    dyWeight 0 Γ β t (exchangeBit x) k w = dyWeight 0 Γ β t x k w := by
  induction k generalizing x t with
  | zero => simp [dyWeight,stay]
  | succ k ih => simp only [dyWeight,← exchange_flip,ih,stay,Pi.zero_apply]

theorem exchange_closed (Γ β : ℝ) (x : Cube n) (k : ℕ) :
    closedWeight 0 Γ β (exchangeBit x) k = closedWeight 0 Γ β x k := by
  funext w
  simp only [closedWeight,exchange_weight,exchange_end,bits_twice.injective.eq_iff]

def exchangePath (p : History n) : History n := record (exchangeBit p.start) p.count p.tape

theorem exchange_meas (n : ℕ) : Measurable (@exchangePath n) :=
  histories (fun x k => measurable_record (exchangeBit x) k)

theorem exchange_law (Γ β : ℝ) (n : ℕ) :
    MeasurePreserving exchangePath (freeLoops n Γ β) (freeLoops n Γ β) := by
  refine ⟨exchange_meas _,?_⟩
  unfold freeLoops gibbsLoops
  rw [Measure.map_smul _ (exchange_meas n).aemeasurable]
  congr 1
  ext S h
  rw [Measure.map_apply (exchange_meas _) h]
  simp only [loopMass,fromStart,Measure.sum_apply _ h,
    Measure.sum_apply _ ((exchange_meas _ ) h)]
  let e := (bits_twice (n:=n)).toPerm
  rw [← e.tsum_eq (fun x => ∑' k, batch 0 Γ β x k S)]
  apply tsum_congr
  intro x
  apply tsum_congr
  intro k
  change batch 0 Γ β x k (exchangePath ⁻¹' S) = batch 0 Γ β (exchangeBit x) k S
  rw [batch,batch,exchange_closed,Measure.map_apply (measurable_record _ _) h,
    Measure.map_apply (measurable_record _ _) (exchange_meas _ h)]
  rfl

-- REPORTS
end SK
end
end
#check SK.bits_twice
#print axioms SK.bits_twice
#check SK.exchange_flip
#print axioms SK.exchange_flip
#check SK.exchange_end
#print axioms SK.exchange_end
#check SK.bits_at
#print axioms SK.bits_at
#check SK.exchange_weight
#print axioms SK.exchange_weight
#check SK.exchange_closed
#print axioms SK.exchange_closed
#check SK.exchange_meas
#print axioms SK.exchange_meas
#check SK.exchange_law
#print axioms SK.exchange_law
