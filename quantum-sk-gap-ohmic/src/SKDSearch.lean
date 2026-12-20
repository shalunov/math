module
public import SKDStream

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

def seek (H : ℕ → Prop) : ℕ :=
  Nat.find (show ∃ n, H n ∨ ¬ ∃ k, H k from by
    by_cases h : ∃ k, H k
    · exact ⟨_,Or.inl h.choose_spec⟩
    exact ⟨0,Or.inr h⟩)

theorem seek_found {H : ℕ → Prop} (h : ∃ k, H k) : H (seek H) :=
  (Nat.find_spec (show ∃ n, H n ∨ ¬∃ k, H k from ⟨_,Or.inl h.choose_spec⟩)).resolve_right (not_not.mpr h)

theorem seek_first {H : ℕ → Prop} {k : ℕ} (u : H k) : seek H ≤ k :=
  Nat.find_min' (show ∃ n, H n ∨ ¬∃ k, H k from ⟨k,Or.inl u⟩) (Or.inl u)

theorem seek_meas {H : P → ℕ → Prop} (h : ∀ k, MeasurableSet {p | H p k}) :
    Measurable (fun p => seek (H p)) := by
  unfold seek
  apply measurable_find
  intro k
  have w : MeasurableSet {p | ∃ k, H p k} := by rw [Set.ofPred_exists]; exact MeasurableSet.iUnion h
  exact (h k).union w.compl

def firstPay (U : Set P) (f : P → ℝ) (z : ℕ → P) :=
  if ∃ k, z k ∈ U then f (z (seek fun k => z k ∈ U)) else 0

omit [MeasurableSpace P] in
theorem pay_step (U : Set P) (f : P → ℝ) (z : ℕ → P) :
    firstPay U f z = if z 0 ∈ U then f (z 0) else firstPay U f (fun k => z k.succ) := by
  by_cases a : z 0 ∈ U
  · have e : seek (fun k => z k ∈ U) = 0 := Nat.eq_zero_of_le_zero (seek_first a)
    rw [firstPay,if_pos ⟨0,a⟩,if_pos a,e]
  rw [if_neg a,firstPay,firstPay]
  by_cases h : ∃ k : ℕ, z k.succ ∈ U
  · have g : ∃ k, z k ∈ U := ⟨_,h.choose_spec⟩
    rw [if_pos g,if_pos h]
    have e : seek (fun k => z k ∈ U) = (seek (fun k => z k.succ ∈ U)).succ := by
      refine le_antisymm (seek_first (H:=fun k => z k ∈ U) (seek_found h)) ?_
      have v := seek_found g
      cases t : seek (fun k => z k ∈ U) with
      | zero => rw [t] at v; contradiction
      | succ k =>
        rw [t] at v
        exact Nat.succ_le_succ (seek_first (H:=fun k => z k.succ ∈ U) v)
    rw [e]
  have w : ¬∃ k, z k ∈ U := by rintro ⟨_|k,hk⟩; exact a hk; exact h ⟨k,hk⟩
  rw [if_neg w,if_neg h]

theorem variable_eval {u : T → ℕ} {K : ℕ → T → P} (b : Measurable u)
    (e : ∀ k, Measurable (K k)) : Measurable (fun x => K (u x) x) := by
  intro V v
  have a : (fun x => K (u x) x) ⁻¹' V = ⋃ k, (u ⁻¹' {k}) ∩ (K k ⁻¹' V) := by
    ext x
    rw [Set.mem_iUnion]
    exact ⟨fun h => ⟨_,rfl,h⟩,by rintro ⟨k,h,m⟩; change u x = k at h; subst k; exact m⟩
  rw [a]
  exact MeasurableSet.iUnion fun k => (b (measurableSet_singleton k)).inter (e k v)

theorem variable_pay {U : T → Set P} (h : ∀ k : ℕ,
    MeasurableSet {z : T × (ℕ → P) | z.2 k ∈ U z.1})
    {F : T → P → ℝ} (e : Measurable (Function.uncurry F)) :
    Measurable (fun z : T × (ℕ → P) => firstPay (U z.1) (F z.1) z.2) := by
  unfold firstPay
  have a : MeasurableSet {z : T × (ℕ → P) | ∃ k, z.2 k ∈ U z.1} := by
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion h
  have b : Measurable (fun z : T × (ℕ → P) => seek fun k => z.2 k ∈ U z.1) := seek_meas h
  refine Measurable.ite a ?_ measurable_const
  exact e.comp (measurable_fst.prodMk (variable_eval b (fun k => (measurable_pi_apply k).comp measurable_snd)))

-- REPORTS
end SK
end
end
#check SK.seek_found
#print axioms SK.seek_found
#check SK.seek_first
#print axioms SK.seek_first
#check SK.seek_meas
#print axioms SK.seek_meas
#check SK.pay_step
#print axioms SK.pay_step
#check SK.variable_eval
#print axioms SK.variable_eval
#check SK.variable_pay
#print axioms SK.variable_pay
