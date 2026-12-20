module
public import SKRBracket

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

variable {x : CloneRetained} {l : Fin m → Fin d} {A : ℕ → PinPanel d} {B : PinPanel d}

theorem fiber_convergence {u : ℕ → ↥Band} {b : ℝ}
    (s : ∀ n, u n ∈ empiricalFiber ρ l (A n)) (a : Tendsto A atTop (𝓝 B))
    (e : ∀ v ∈ empiricalFiber ρ l B, v.val = b) :
    Tendsto (fun n => (u n).val) atTop (𝓝 b) := by
  apply tendsto_of_subseq_tendsto
  intro r hr
  obtain ⟨v,φ,t,z⟩ := CompactSpace.tendsto_subseq (u ∘ r)
  have i := fiber_closed (ρ:=ρ) (l:=l) (fun n => s (r (φ n))) ((a.comp hr).comp t.tendsto_atTop) z
  rw [← e v i]
  exact ⟨φ,continuous_subtype_val.continuousAt.tendsto.comp z⟩

theorem restored_limit (h : retainedAlong hg hb N i ρ) (f : onFiber ρ x)
    (r : ℕ → (Fin d ↪ ℕ)) (a : Tendsto (fun n => panelRead (r n) x.1) atTop (𝓝 B))
    (l : Fin m → Fin d) {b : ℝ} (e : ∀ v ∈ empiricalFiber ρ l B, v.val = b) :
    Tendsto (fun n => restoredMean ρ x (cloneGlobalMomentKey (r n) l)) atTop (𝓝 b) := by
  choose u v hu hv p using fun n => fiber_bracket h f (r n) l
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (fiber_convergence hu a e) (fiber_convergence hv a e)
    (fun n => (p n).1) (fun n => (p n).2)

theorem bracket_limit (h : retainedAlong hg hb N i ρ) (f : onFiber ρ x)
    (r : ℕ → (Fin d ↪ ℕ)) (a : Tendsto (fun n => panelRead (r n) x.1) atTop (𝓝 B))
    (l : Fin m → Fin d) :
    ∃ u v : ↥Band, u ∈ empiricalFiber ρ l B ∧ v ∈ empiricalFiber ρ l B ∧
      ∃ b ∈ Set.Icc u.val v.val, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => restoredMean ρ x (cloneGlobalMomentKey (r (φ n)) l)) atTop (𝓝 b) := by
  choose u v hu hv p using fun n => fiber_bracket h f (r n) l
  let y : ℕ → ↥Band := fun n => ⟨restoredMean ρ x (cloneGlobalMomentKey (r n) l),
    (u n).property.1.trans (p n).1, (p n).2.trans (v n).property.2⟩
  obtain ⟨⟨c,d',b⟩,φ,t,z⟩ := CompactSpace.tendsto_subseq (fun n => (u n,v n,y n))
  have L := z.fst_nhds
  have R := z.snd_nhds.fst_nhds
  have V := continuous_subtype_val.continuousAt.tendsto.comp z.snd_nhds.snd_nhds
  exact ⟨c,d',fiber_closed (fun n => hu (φ n)) (a.comp t.tendsto_atTop) L,
    fiber_closed (fun n => hv (φ n)) (a.comp t.tendsto_atTop) R,b.val,
    ⟨le_of_tendsto_of_tendsto' (continuous_subtype_val.continuousAt.tendsto.comp L) V
        (fun n => (p (φ n)).1),
      le_of_tendsto_of_tendsto' V (continuous_subtype_val.continuousAt.tendsto.comp R)
        (fun n => (p (φ n)).2)⟩,φ,t,V⟩

-- REPORTS
end SK
end
end
#check SK.fiber_convergence
#print axioms SK.fiber_convergence
#check SK.restored_limit
#print axioms SK.restored_limit
#check SK.bracket_limit
#print axioms SK.bracket_limit
