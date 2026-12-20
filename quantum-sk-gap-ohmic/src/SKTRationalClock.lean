module
public import SKTEquiclock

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


theorem rational_clock {Y : ℕ → ℝ → ℝ} {e : ℕ → ℝ}
    (v : ∀ k t, Y k t ∈ Set.Icc (0:ℝ) 1)
    (a : 0 ≤ B) (p : Tendsto e atTop (𝓝 0))
    (b : ∀ k t u, |Y k t-Y k u| ≤ e k + B * |t-u|) :
    ∃ (φ : ℕ → ℕ) (S : ℝ → ℝ), StrictMono φ ∧ Continuous S ∧
      (∀ t, S t ∈ Set.Icc (0:ℝ) 1) ∧ (∀ t, Tendsto (fun n => Y (φ n) t) atTop (𝓝 (S t))) := by
  obtain ⟨c,_,φ,i,l⟩ := (isCompact_Icc (a:=fun _ : ℚ => (0:ℝ)) (b:=fun _ => (1:ℝ))).tendsto_subseq
    (x:=fun k (q : ℚ) => Y k q) (fun k => ⟨fun q => (v k q).1,fun q => (v k q).2⟩)
  have m := p.comp i.tendsto_atTop
  have r (t : ℝ) : CauchySeq (fun n => Y (φ n) t) := by
    rw [Metric.cauchySeq_iff]
    intro ε h
    obtain ⟨q,g⟩ := exists_rat_near t (by positivity : 0 < ε/(8*(B+1)))
    have z : B * |t-q| < ε/8 := by
      rw [lt_div_iff₀ (by positivity : 0<8*(B+1))] at g
      linarith [abs_nonneg (t-(q:ℝ))]
    obtain ⟨N,w⟩ := eventually_atTop.1 ((m.eventually
      (gt_mem_nhds (by positivity : (0:ℝ)<ε/8))).and
      (Metric.tendsto_nhds.mp (tendsto_pi_nhds.mp l q) (ε/8) (by positivity)))
    have A (n) (hn : N ≤ n) : |Y (φ n) t-c q| < ε/2 := by
      obtain ⟨u,j⟩ := w n hn
      rw [Real.dist_eq] at j
      change |Y (φ n) q-c q| < _ at j
      change e (φ n) < _ at u
      exact (abs_sub_le _ (Y (φ n) q) _).trans_lt (by linarith [b (φ n) t q])
    refine ⟨N,fun n hn k hk => ?_⟩
    rw [Real.dist_eq]
    exact (abs_sub_le _ (c q) _).trans_lt (by rw [abs_sub_comm (c q)];linarith [A n hn,A k hk])
  choose S g using fun t => cauchySeq_tendsto_of_complete (r t)
  refine ⟨φ,S,i,?_,fun t => isClosed_Icc.mem_of_tendsto (g t)
    (Eventually.of_forall fun _ => v _ _),g⟩
  apply LipschitzWith.continuous (K:=NNReal.mk B a)
  apply LipschitzWith.of_dist_le_mul
  intro t u
  have k := le_of_tendsto_of_tendsto ((g t).sub (g u)).abs (m.add_const (B * |t-u|))
    (Eventually.of_forall fun n => b (φ n) t u)
  rw [Real.dist_eq,Real.dist_eq]
  rwa [zero_add] at k

-- REPORTS
end SK
end
end
#check SK.rational_clock
#print axioms SK.rational_clock
