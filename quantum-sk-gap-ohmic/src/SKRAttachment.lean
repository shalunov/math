module
public import SKRSupportLink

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

variable {l : ℕ} {J : Sample n}

variable {M : ℕ → ℕ} {η : ProbabilityMeasure (R102RetainedGrid β)}

def persistentFiber (Γ β : ℝ) (M : ℕ → ℕ) (w : Fin m → Fin d) (B : PinPanel d) : Set ↥Band :=
  {z | ∀ U ∈ 𝓝 (B,z), MeasurableSet U → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ k in atTop, δ < deletedEvent Γ β (M k) w
        ((fun y : MarkedPanel d => (y.1,y.2.2)) ⁻¹' U)}

def persistentHits (Γ : ℝ) (hb : 0 < β) (M : ℕ → ℕ) (ρ : ProbabilityMeasure CloneRetained)
    (x : CloneRetained) (j : ℕ) :=
  ∀ d m (w : Fin m → Fin d),
    let S := persistentFiber Γ β M w (physicalSplit hb x j d)
    S = empiricalFiber ρ w (physicalSplit hb x j d) ∧ S.Nonempty ∧
    ∀ b (ψ : ℕ → ℕ), Tendsto ψ atTop atTop →
      ∃ u ∈ S, ∃ v ∈ S, ∃ c ∈ Set.Icc u.val v.val, ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun n => hitAverage hb ρ j w b (ψ (φ n)) x) atTop (𝓝 c)

theorem pin_persistence (a : atLastSite hg hb M ν ρ η)
    {x : CloneRetained} (f : sampledPhysical Γ hb ρ x) (j : ℕ) :
    persistentHits Γ hb M ρ x j := by
  intro d m w S
  obtain ⟨u,r⟩ := f.2.2.1 j
  have k : S = empiricalFiber ρ w (physicalSplit hb x j d) :=
    Set.ext fun z => (deleted_empirical_fiber a w _ z).symm
  refine ⟨k,k.symm ▸ split_fiber_nonempty a.2.1.1 f.1 u r w,?_⟩
  intro b ψ t
  obtain ⟨p,q,ep,eq,c,y,φ,l,v⟩ := bracket_limit a.2.1.1 f.2.1
    (fun n => hitScan hb j d (ψ n) x.1) ((hits_converge f.1 u r d).comp t) w
  refine ⟨p,k.symm ▸ ep,q,k.symm ▸ eq,c,y,φ,l,v.congr' ?_⟩
  exact Eventually.of_forall fun n => (f.2.2.2 j (ψ (φ n)) d m w b).symm

theorem same_physical_attachment (h : GridLimit hg hb ν) :
    ∃ (M : ℕ → ℕ) (ρ : ProbabilityMeasure CloneRetained) (η : ProbabilityMeasure (R102RetainedGrid β)),
      atLastSite hg hb M ν ρ η ∧
      (∀ᵐ y ∂η.toMeasure, physicalAt hg hb (fun k => M k+1) ρ y.1 0 y.2 ∧
        persistentHits Γ hb M ρ y.1 0) ∧
      (∀ᵐ x ∂ρ.toMeasure, ∀ j, persistentHits Γ hb M ρ x j ∧
        ∃ w, physicalAt hg hb (fun k => M k+1) ρ x j w) ∧
      (∀ᵐ w ∂ν.toMeasure, ∃ x, physicalAt hg hb (fun k => M k+1) ρ x 0 w ∧
        persistentHits Γ hb M ρ x 0) ∧
      ∀ d m (r : Fin d ↪ ℕ) (w : Fin m → Fin d) (F : MarkedPanel d →ᵇ ℝ), (∀ p, |F p| ≤ 1) →
        ∀ L : ℕ → ℕ, Tendsto L atTop atTop →
        Tendsto (fun k => ∫ z, dataResponse β F z ∂(physicalDataLaw hg hb w (L k) (M k)).toMeasure)
          atTop (𝓝 (∫ x, F (markedRead r w x) ∂ρ.toMeasure)) := by
  obtain ⟨M,ρ,η,a,e,f,g,_⟩ := retained_successor_attachment h
  refine ⟨M,ρ,η,a,?_,?_,?_,fun _ _ r w F b _ t => physical_data_limit a r w F b t⟩
  · filter_upwards [e] with y l
    exact ⟨l,pin_persistence a l.1 0⟩
  · filter_upwards [f] with x l
    intro j
    obtain ⟨w,p⟩ := l j
    exact ⟨pin_persistence a p.1 j,w,p⟩
  · filter_upwards [g] with w l
    obtain ⟨x,p⟩ := l
    exact ⟨x,p,pin_persistence a p.1 0⟩

-- REPORTS
end SK
end
end
#check SK.pin_persistence
#print axioms SK.pin_persistence
#check SK.same_physical_attachment
#print axioms SK.same_physical_attachment
