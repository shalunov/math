import FirstJump.Majorants.InternalCoding

/-! The ordinal used by EstimateReceiver is zero-based. The test whose
printed level is n+1 supplies the stronger mass bound at every grid depth.
All names, finite stages and sample indices stay inside M. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Majorants.Internal.L2
universe u
variable {M : Model.{u}}
open Classical RR.Internal Computes Consumer Chart
open FirstJump.Coding.Internal (Majorant word slot_spec)
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500

variable {E b : Real M} {lev row g : Fn M} {G : Real M → Fn M} {b₀ : Real M → Real M}

/-- Only the root inequality is weakened. The event and every coordinate
of the selected chart stay unchanged. -/
theorem lower_budget (s : Family E lev b g) (lev' : Fn M) (u : ∀ h, lev' h ≤ lev h) :
    Family E lev' b g := by
  refine ⟨s.valid,s.cube,s.coherent,?_,s.dominates⟩
  intro h p
  exact ll (FirstJump.Coding.Internal.scale_order _ (u h)) (s.root h p)

/-- The grid already has Coding's required type. Use its original theorem
at the predecessor budget and keep the very same row function. -/
theorem grid_majorant_succ (ad : AD M) (gdef : Graph G) (cont : Continuous G)
    (r : Inside row) (idx : ∀ n, lev (row n) = S n)
    (s : ∀ x, Family E lev (b₀ x) (G x)) : Majorant (grid G row) := by
  let lev' := fun h => pred (lev h)
  have l : ∀ h, lev' h ≤ lev h := by
    intro h
    unfold lev'
    rcases casesN (lev h) with e | ⟨k,e⟩
    · rw [e,pred0]
      exact refl _
    rw [e,pred_s]
    exact .inr (next _)
  exact grid_majorant (lev:=lev') ad gdef cont r
    (fun n => by rw [show lev' (row n) = pred (lev (row n)) from rfl,idx,pred_s])
    (fun x => lower_budget (s x) lev' l)

/-- Exact printed-level estimate, including at depth zero. -/
theorem grid_printed_budget (idx : ∀ n, lev (row n) = S n)
    (s : ∀ x, Family E lev (b₀ x) (G x)) (n : N M) (x : Real M) (q : N M) :
    stretch (Rounding.accum (grid G row n x q) (pow q)) (S n) ≤
      FirstJump.Coding.Internal.mass q := by
  have a := s x
  have b := a.root (row n)
  rw [idx] at b
  exact exact_root (list q) a.valid a.coherent b q (refl _)

/-- Any earlier seed trial is bounded on every tape by the current
prefix mean, with only the one-tick error of downward rounding. -/
theorem trial_to_grid (s : Family E lev b g) (h : N M) (a : Real M)
    {j q : N M} (u : j ≤ q) :
    stretch (size (Fiber E b (Chart.record g) h j a) j) q ≤
      stretch (S (approx g h q q a)) j := by
  have f := fiber_mass E b (Chart.record g) h a u
  have d := s.dominates h a q (ev q) (refl _) q
  apply cancel_stretch (n:=ev q)
  rw [stretch_swap,stretch_swap _ j]
  apply ll (stretch_mono _ f)
  rw [stretch_swap]
  exact stretch_mono _ (ll d (stretch_mono _ (s.valid.narrow _ _)))

/-- The coordinate at the actual sample index of Coding, with no change
of enumeration or grid resolution. -/
theorem grid_fiber (s : ∀ x, Family E lev (b₀ x) (G x)) (row : Fn M)
    (n : N M) (x a : Real M) {j q : N M} (u : j ≤ q) :
    let i := FirstJump.Coding.Internal.slot q (Cyl a q)
    i < pow q ∧ stretch (size (Fiber E (b₀ x) (Chart.record (G x)) (row n) j a) j) q ≤
      stretch (S (grid G row n x q i)) j := by
  have w : Level q (Cyl a q) := ⟨a,rfl⟩
  obtain ⟨t,e⟩ := slot_spec w
  refine ⟨t,?_⟩
  unfold grid
  rw [e,← approxW (G x) (row n) q q a _ (agreeCyl (sample_mem _))]
  exact trial_to_grid (s x) _ _ u

end FirstJump.Majorants.Internal.L2
