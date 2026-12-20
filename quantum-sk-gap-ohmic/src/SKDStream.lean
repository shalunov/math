module
public import SKDWeight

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

variable {M : ℕ → ℕ} {η : ProbabilityMeasure (R102RetainedGrid β)}

abbrev iidStream (μ : Measure P) [IsProbabilityMeasure μ] :=
  Measure.infinitePi (fun _ : ℕ => μ)

def takeLane (j : ℕ) (r : ℕ → ℕ) (z : ℕ → P) := (z j,fun n => z (r n))

theorem lane_meas (j : ℕ) (r : ℕ → ℕ) : Measurable (takeLane (P:=P) j r) :=
  (measurable_pi_apply _).prodMk (measurable_pi_lambda _ fun _ => measurable_pi_apply _)

theorem head_tail_law (μ : Measure P) [IsProbabilityMeasure μ] :
    (iidStream μ).map (takeLane 0 Nat.succ) = μ.prod (iidStream μ) := by
  let f : ℕ → ℕ × ℕ := fun n => Nat.casesOn n (0,0) (fun k => (1,k))
  have u : Function.Injective f := by
    rintro (_|a) (_|b) h <;> simp_all [f]
  let g := fun (z : (ℕ × ℕ) → P) (n : ℕ) => z (f n)
  let W := iidStream (iidStream μ)
  let b := (MeasurableEquiv.curry ℕ ℕ P).symm
  have w : (W.map b).map g = iidStream μ := by
    unfold W iidStream b
    rw [Measure.infinitePi_map_curry_symm (fun (_ _ : ℕ) => μ)]
    exact @Measure.map_infinitePi_infinitePi_of_inj (ℕ × ℕ) ℕ (fun _ => P) _
      (fun _ => μ) _ _ u
  let h := fun z : ℕ → ℕ → P => (z 0,z 1)
  have e : W.map h = (iidStream μ).prod (iidStream μ) :=
    @Measure.infinitePi_map_eval_prod ℕ (fun _ => ℕ → P) _ (fun _ => iidStream μ) _ 0 1 zero_ne_one
  let v : (ℕ → P) × (ℕ → P) → P × (ℕ → P) := Prod.map (fun z => z 0) id
  have t : ((iidStream μ).prod (iidStream μ)).map v = μ.prod (iidStream μ) := by
    rw [← Measure.map_prod_map _ _ (measurable_pi_apply 0) measurable_id, Measure.map_id]
    rw [iidStream,Measure.infinitePi_map_eval]
  rw [← t,← e,Measure.map_map (show Measurable v by unfold v; fun_prop)
    (show Measurable h by unfold h; fun_prop)]
  calc
    _ = ((W.map b).map g).map (takeLane 0 Nat.succ) := by rw [w]
    _ = _ := by
      have k : Measurable g := measurable_pi_lambda _ fun _ => measurable_pi_apply _
      rw [Measure.map_map (lane_meas ..) k,Measure.map_map ((lane_meas ..).comp k) b.measurable]
      rfl

theorem lane_law (μ : Measure P) [IsProbabilityMeasure μ] {r : ℕ → ℕ}
    (e : Function.Injective r) (u : ∀ k, j ≠ r k) :
    (iidStream μ).map (takeLane j r) = μ.prod (iidStream μ) := by
  let f : ℕ → ℕ := fun n => Nat.casesOn n j r
  have i : Function.Injective f := by
    rintro (_|a) (_|b) h
    · rfl
    · exact (u b h).elim
    · exact (u a h.symm).elim
    exact congrArg Nat.succ (e h)
  have c : (iidStream μ).map (fun z k => z (f k)) = iidStream μ :=
    @Measure.map_infinitePi_infinitePi_of_inj ℕ ℕ (fun _ => P) _ (fun _ => μ) _ _ i
  have q := congrArg (fun ν : Measure (ℕ → P) => ν.map (takeLane 0 Nat.succ)) c
  have m : Measurable (fun (z : ℕ → P) k => z (f k)) := measurable_pi_lambda _ fun _ => measurable_pi_apply _
  rw [Measure.map_map (lane_meas ..) m,
    head_tail_law] at q
  exact q

-- REPORTS
end SK
end
end
#check SK.lane_meas
#print axioms SK.lane_meas
#check SK.head_tail_law
#print axioms SK.head_tail_law
#check SK.lane_law
#print axioms SK.lane_law
