module
public import SKArrayRowTest

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X D : Kern}
variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

variable {A E : Set ReplicaTape} {i j e : ℕ} {B : Set ↥Band}

def shiftTape (f : ℕ → ℕ) (x : ReplicaTape) : ReplicaTape := fun t => x (f t.1,f t.2)

def Seen (m : ℕ) (A : Set ReplicaTape) :=
  ∃ S : Set (ReplicaPanel m), MeasurableSet S ∧ A = firstPanel m ⁻¹' S

theorem seen_meas (a : Seen m A) : MeasurableSet A := by
  obtain ⟨_,h,rfl⟩ := a
  exact (first_panel_cont m).measurable h

theorem seen_more (a : Seen m A) (l : m ≤ n) : Seen n A := by
  obtain ⟨S,h,rfl⟩ := a
  let f := fun x : ReplicaPanel n => fun z : Fin m × Fin m =>
    x (Fin.castLE l z.1, Fin.castLE l z.2)
  exact ⟨f ⁻¹' S,(show Measurable f by unfold f;fun_prop) h,rfl⟩

theorem seen_inter (a : Seen m A) (b : Seen m E) : Seen m (A ∩ E) := by
  obtain ⟨S,h,rfl⟩ := a
  obtain ⟨T,w,rfl⟩ := b
  exact ⟨S ∩ T,h.inter w,rfl⟩

theorem seen_swap (a : Seen m A) (hi : i < n) (hj : j < n) (h : m ≤ n) :
    Seen n (shiftTape (Equiv.swap i j) ⁻¹' A) := by
  obtain ⟨S,b,rfl⟩ := a
  have g (u : Fin m) : Equiv.swap i j u.val < n := by
    rw [Equiv.swap_apply_def]
    split_ifs <;> first | assumption | exact lt_of_lt_of_le u.2 h
  let l := fun u : Fin m => (⟨_,g u⟩ : Fin n)
  let f := fun x : ReplicaPanel n => fun z : Fin m × Fin m => x (l z.1,l z.2)
  exact ⟨f ⁻¹' S,(show Measurable f by unfold f;fun_prop) b,rfl⟩

theorem seen_pair (hi : i < n) (hj : j < n) (b : MeasurableSet B) :
    Seen n {x : ReplicaTape | x (i,j) ∈ B} :=
  ⟨_,measurable_pi_apply ((⟨i,hi⟩ : Fin n),(⟨j,hj⟩ : Fin n)) b,rfl⟩

theorem panel_exchange (s : SelectedArray Γ β γ X N v ρ) (f : Fin m → ℕ) (hf : Function.Injective f) :
    ρ.toMeasure.map (subPanel f) = panelLaw ρ m := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  have h := F.continuous
  rw [integral_map (sub_panel_cont f).measurable.aemeasurable h.aestronglyMeasurable,
    panelLaw,integral_map (first_panel_cont m).measurable.aemeasurable h.aestronglyMeasurable]
  exact tendsto_nhds_unique (s.sample f hf F h) (s.sample Fin.val Fin.val_injective F h)

theorem seen_exchange (s : SelectedArray Γ β γ X N v ρ) (a : Seen m A)
    {f : ℕ → ℕ} (hf : Function.Injective f) :
    ρ.toMeasure.real (shiftTape f ⁻¹' A) = ρ.toMeasure.real A := by
  obtain ⟨S,b,rfl⟩ := a
  have g := congrArg (fun μ : Measure (ReplicaPanel m) => μ S)
    (panel_exchange s _ (hf.comp (Fin.val_injective (n:=m))))
  change (ρ.toMeasure.map _) S = (ρ.toMeasure.map _) S at g
  rw [Measure.map_apply (sub_panel_cont _).measurable b,Measure.map_apply (first_panel_cont m).measurable b] at g
  exact congrArg ENNReal.toReal g

-- REPORTS
end SK
end
end
#check SK.seen_meas
#print axioms SK.seen_meas
#check SK.seen_more
#print axioms SK.seen_more
#check SK.seen_inter
#print axioms SK.seen_inter
#check SK.seen_swap
#print axioms SK.seen_swap
#check SK.seen_pair
#print axioms SK.seen_pair
#check SK.panel_exchange
#print axioms SK.panel_exchange
#check SK.seen_exchange
#print axioms SK.seen_exchange
