import FirstJump.Estimates.Coded
import FirstJump.Majorants.Coding

/-! The field to which Fatou applies is the selected conditional event probability,
not the L² representative. -/
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal NNReal
noncomputable section
namespace FirstJump.Estimates


variable {ι D : Type} {cyl : D → Set Tape} {C : ι → Set Tape}
  {lev : ι → ℕ} {run : ι → ℕ → Majorants.Input Tape Tape → Option D}

abbrev TrimFamily (cyl : D → Set Tape) (C : ι → Set Tape) (lev : ι → ℕ)
    (run : ι → ℕ → Majorants.Input Tape Tape → Option D) :=
  Majorants.Family Coding.ν (fun i => (2 : ℝ)⁻¹ ^ lev i)
    (Majorants.trimmedB μ cyl C lev run)

def selected (F : TrimFamily cyl C lev run) (r : ℕ → ι) (sel : Tape → F.L)
    (n : ℕ) : Field :=
  fun x y => Majorants.trimmedB μ cyl C lev run (r n) ((sel x).val,y)

theorem selected_bounds [Countable ι]
    (hC : ∀ i, μ (C i) ≠ 0) (ho : ∀ d, IsOpen (cyl d))
    (hw : ∀ i n d, IsOpen {y | run i n y = some d})
    (F : TrimFamily cyl C lev run) (r : ℕ → ι) (sel : Tape → F.L) (hs : Continuous sel)
    (n : ℕ) :
    LowerSemicontinuous (Function.uncurry (selected F r sel n)) ∧
    (∀ a y, selected F r sel n a y ∈ Icc (0 : ℝ) 1) ∧
    (∀ a, ∀ᵐ y ∂ν, selected F r sel n a y ≤ F.codingField r sel n a y) := by
  obtain ⟨hl,hb,_⟩ := Majorants.tape_majorants μ cyl C lev run hC ho hw
  have h : Continuous (fun p : Tape × Pair => ((sel p.1).val,p.2)) :=
    ((continuous_subtype_val.comp hs).comp continuous_fst).prodMk continuous_snd
  exact ⟨(hl (r n)).comp h,fun _ _ => hb _ _,F.codingDominates r sel n⟩

end FirstJump.Estimates
