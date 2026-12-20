module
public import SKRInsertionLimit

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

abbrev RepGrid (l d : ℕ) := (Fin l × Fin d) × Fin l × Fin d
abbrev BatchData (l d : ℕ) :=
  ℝ × (RepGrid l d → Kern) × (RepGrid l d → Kern) × (Fin l → ℝ) × (Fin l → ℝ)

def panelData (β : ℝ) (w : Fin m → Fin d) (z : BathDraw n d l) : BatchData l d :=
  (addedFraction n,
   fun j => Rblock β (z j.1.1 j.1.2).1 (z j.2.1 j.2.2).1,
   fun j => Rblock β (z j.1.1 j.1.2).2 (z j.2.1 j.2.2).2,
   fun i => clone_original_actual_empirical_moment β w (fun a => (z i a).1),
   fun i => cloneOriginalSiteMoment β w (fun a => (z i a).2) 0)

def dataGram (β : ℝ) (z : BatchData l d) : CovPanel l := fun p =>
  ∑ a : Fin d, ∑ b : Fin d, β^2*(1-z.1) * inner ℝ
    (z.2.1 ((p.1,a),(p.2,b))) (z.2.2.1 ((p.1,a),(p.2,b)))

def dataPanel (z : BatchData l d) (i : Fin l) : MarkedPanel d :=
  (fun p => (1-z.1) • z.2.1 ((i,p.1),(i,p.2)) + z.1 • z.2.2.1 ((i,p.1),(i,p.2)),
   boundBand (z.2.2.2.2 i),
   boundBand ((1-z.1)*z.2.2.2.1 i + z.1*z.2.2.2.2 i))

def dataResponse (β : ℝ) (F : MarkedPanel d →ᵇ ℝ) (z : BatchData l d) :=
  gramReading (dataGram β z, fun i => F (dataPanel z i))

theorem data_continuous [NeZero l] (β : ℝ) (F : MarkedPanel d →ᵇ ℝ) :
    Continuous (dataResponse (l:=l) β F) := by
  apply gram_continuous.comp
  refine Continuous.prodMk ?_ (continuous_pi fun i => F.continuous.comp ?_)
  · unfold dataGram
    fun_prop
  · unfold dataPanel
    have h := band_continuous
    fun_prop

theorem data_cov (hn : 0 < n) (β : ℝ) (w : Fin m → Fin d) (z : BathDraw n d l) :
    dataGram β (panelData β w z) = rawGram (drawLoad β z) := by
  funext p
  have q : 1 - addedFraction n = cavityAmp n ^ 2 := by
    rw [addedFraction,cavity_amp_sq]
    field_simp
    ring
  simp only [dataGram,panelData,q,rawGram,rowDot,drawLoad,full_cov hn]

theorem data_exact (hb : 0 < β) (hn : 0 < n) (w : Fin m → Fin d) (z : BathDraw n d l)
    (i : Fin l) :
    dataPanel (panelData β w z) i =
      decodeMarked (lastSpin n) w (readMany d (stitch β) (z i)) := by
  refine Prod.ext (funext fun j => (add_block hb hn (z i j.1) (z i j.2)).symm)
    (Prod.ext (congrArg boundBand (add_moment hb hn w (z i)).1.symm)
      (congrArg boundBand (add_moment hb hn w (z i)).2.symm))

theorem data_response_exact [NeZero l] (hb : 0 < β) (hn : 0 < n)
    (w : Fin m → Fin d) (z : BathDraw n d l) (F : MarkedPanel d →ᵇ ℝ) (b : ∀ x, |F x| ≤ 1) :
    dataResponse β F (panelData β w z) =
    ∫ g, physicalBatch β g (F ∘ decodeMarked (lastSpin n) w) z ∂white (Fin n) := by
  rw [draw_exact β z (F:=F ∘ decodeMarked (lastSpin n) w) (fun _ => b _),
    dataResponse,data_cov hn]
  simp only [data_exact hb hn]
  rfl

-- REPORTS
end SK
end
end
#check SK.data_continuous
#print axioms SK.data_continuous
#check SK.data_cov
#print axioms SK.data_cov
#check SK.data_exact
#print axioms SK.data_exact
#check SK.data_response_exact
#print axioms SK.data_response_exact
