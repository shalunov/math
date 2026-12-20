module
public import SKTGraft

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l b : ℕ} {Γ β γ p d a s t u v B C : ℝ} {X D : Kern}
variable {α : Measure ↥Band} {w r : ℕ → ℝ} {c : LeafCode m}
variable {I J P : Type} [Fintype I] [Fintype J] [MeasurableSpace P]
variable {μ : Measure P} {f g : P → ℝ}


variable {Q : Type} [MeasurableSpace Q] {ν : Measure Q}
variable {F : ℝ → ℝ}

theorem light_pull {u : Q → P} (e : MeasurePreserving u ν μ) (h : lightLog μ f) :
    lightLog ν (fun y => f (u y)) :=
  ⟨h.1.comp e.measurable,fun a =>
    (e.integrable_comp (measurable_const.mul h.1).exp.aestronglyMeasurable).mpr (h.2 a)⟩

theorem cap_pull {u : Q → P} (e : MeasurePreserving u ν μ) (h : lightLog μ f)
    (a : logCap μ p f B) : logCap ν p (fun y => f (u y)) B := by
  unfold logCap
  rw [sampled_integral e h.1,
    sampled_integral e (g:=fun x => Real.exp (p*f x)) (measurable_const.mul h.1).exp]
  exact a

theorem light_draw (i : I) (s : ℝ) : lightLog (white I) (fun z => s*z i) := by
  simpa [ite_mul] using light_wind (fun j => if i=j then s else 0)

def treeNum (c : LeafCode m) (r : ℕ → ℝ) (F : ℝ → ℝ)
    (x : Fin n → ℝ) (z : Fin n × Wind m l → ℝ) :=
  logPool (fun j => ∑ i, F (x i + trailSum c r (fun e => z (i,e)) j))

def treeCost (c : LeafCode m) (r : ℕ → ℝ) (z : Wind m l → ℝ) :=
  logPool (trailSum c r z)

def treeMove (c : LeafCode m) (r : ℕ → ℝ) (F : ℝ → ℝ)
    (x : Fin n → ℝ) (z : (Fin n → ℝ) × (Fin n × Wind m l → ℝ)) :=
  treeNum c (shiftSeq r) F (fun a => x a + r 0*z.1 a) z.2

theorem light_cost [NeZero m] (c : LeafCode m) (r : ℕ → ℝ) (l : ℕ) :
    lightLog (white (Wind m l)) (treeCost c r) := by
  unfold treeCost
  apply light_pool
  intro j
  unfold trailSum
  apply light_sum
  exact fun t => light_draw _ _

theorem light_move [NeZero m] (c : LeafCode m) (r : ℕ → ℝ) (h : controlledLog C F)
    (x : Fin n → ℝ) (l : ℕ) :
    lightLog ((white (Fin n)).prod (white (Fin n × Wind m l))) (treeMove c r F x) := by
  unfold treeMove treeNum
  apply light_pool
  intro j
  apply light_sum
  intro i
  have h₀ := light_pull (measurePreserving_fst (μ:=white (Fin n))
    (ν:=white (Fin n × Wind m l))) (light_draw i (r 0))
  have h₁ : lightLog (white (Fin n × Wind m l))
      (fun z => trailSum c (shiftSeq r) (fun e => z (i,e)) j) := by
    unfold trailSum
    apply light_sum
    exact fun t => light_draw _ _
  have e := light_add (light_add (light_const _ (x i)) h₀)
    (light_pull measurePreserving_snd h₁)
  exact light_dom (B:=C) e (h.1.comp e.1) (fun _ => h.2 _)

-- REPORTS
end SK
end
end
#check SK.light_pull
#print axioms SK.light_pull
#check SK.cap_pull
#print axioms SK.cap_pull
#check SK.light_draw
#print axioms SK.light_draw
#check SK.light_cost
#print axioms SK.light_cost
#check SK.light_move
#print axioms SK.light_move
