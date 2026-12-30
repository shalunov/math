import FirstJump.Assemble
import FirstJump.Majorants.Coding

/-! Use one simultaneous majorant family before selecting the indices.
Here the program outputs may include silent proposals, distinct from
a missing step. The written test at level n+1 is indexed by n. -/
open Set MeasureTheory Filter
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape rawCylinder)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.MissingMass (join)
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open FirstJump.Attainment FirstJump.Majorants
noncomputable section
namespace FirstJump.Recovery.MajorBridge
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500

abbrev Row := ℕ × List Bool × ℕ
def level (i : Row) : ℕ := i.2.2 + 1
def cell (i : Row) := rawCylinder i.2.1
def atLevel (j : ℕ) (c : List Bool) (n : ℕ) : Row := (j,c,n-1)

structure Streams (D : Type) where
  cyl : D → Set Tape
  run : Row → ℕ → Input Tape Tape → Option D
  opened : ∀ d, IsOpen (cyl d)
  step : ∀ i n d, IsOpen {y | run i n y = some d}

variable {D : Type} (A : Streams D)

abbrev Solutions := Majorants.Family Coding.ν (fun i => (2:ℝ)⁻¹ ^ level i)
  (trimmedB fairHaar A.cyl cell level A.run)

def events (j : ℕ) (c : List Bool) (p : Tape → Tape × Cube) : Recovery.Family :=
  fun n v s m => {u | ((p v,(m,u)),s) ∈ event fairHaar A.cyl (A.run (j,c,n))
    ((2:ℝ)⁻¹ ^ (n+1))}

theorem joint (j : ℕ) (c : List Bool) {p : Tape → Tape × Cube} (h : Continuous p) (n : ℕ) :
    IsOpen {x : (Tape × Tape) × Tape × Tape |
      x.2.2 ∈ events A j c p n x.1.1 x.1.2 x.2.1} :=
  (event_open fairHaar A.cyl (A.run (j,c,n)) _ A.opened (A.step _)).preimage
    (f := fun x : (Tape × Tape) × Tape × Tape => ((p x.1.1,x.2),x.1.2)) (by fun_prop)

def B (W : Recovery.Family) (c : List Bool) (n : ℕ) (v : Tape) (w : Tape × Tape) :=
  (conditioned c).real {s | w.2 ∈ W n v s w.1}

/-- All j,C have already been considered when F is chosen. The
domination clause deliberately ranges over almost every pair. -/
theorem simultaneous :
    ∃ F : Solutions A, ∀ j c, ∀ (sel : Tape → F.L), Continuous sel →
      Coding.Bounds (F.codingField (atLevel j c) sel) ∧
      (∃ S : Coding.Schedule, Coding.Good (F.codingField (atLevel j c) sel) S) ∧
      ∀ n v, ∀ᵐ w ∂Coding.ν,
        B (events A j c (fun x => (sel x).val)) c n v w ≤
          F.codingField (atLevel j c) sel (n+1) v w := by
  have mass (i : Row) : fairHaar (cell i) ≠ 0 := fun e =>
    (cell_pos i.2.1).ne' (by rw [measureReal_def,show fairHaar (rawCylinder i.2.1) = 0 from e,
      ENNReal.toReal_zero])
  obtain ⟨F,g⟩ := fair_majorants A.cyl cell level A.run mass A.opened A.step
  refine ⟨F,fun j c sel cont => ?_⟩
  have k := g (atLevel j c) (fun n h => Nat.sub_add_cancel h) sel cont
  exact ⟨k.1,k.2,fun n v => F.codingDominates (atLevel j c) sel (n+1) v⟩

/-- Convert Condition P on regular successful raw computations to the
inner law needed by recovery. No assertion about m belonging to the
second open set is used. -/
theorem inner {j a : ℕ} {c : List Bool} {p : Tape → Tape × Cube} {m : Tape → Tape}
    {v u : Tape} {G : Set Tape} (good : 99/100 < (conditioned c).real G)
    (live : ∀ s ∈ G, ∀ n k, ∃ d, A.run (j,c,n) k (p v,m v,s) = some d)
    (success : ∀ s ∈ G, ∀ n,
      (join (u,s),m v) ∈ actualTestLevel a n ∧
      fairHaar ((Prod.mk (join (u,s)) ⁻¹' actualTestLevel a n) \
        Trim.raw A.cyl (A.run (j,c,n)) (p v,m v,s)) = 0 ∧
      fairHaar.real (Trim.raw A.cyl (A.run (j,c,n)) (p v,m v,s)) ≤ (2:ℝ)⁻¹ ^ (n+1)) :
    innerSuccess c a m (events A j c p) v u := by
  refine ⟨G,good,fun s h n => ?_⟩
  obtain ⟨t,l,b⟩ := success s h n
  have e : events A j c p n v s (m v) = Trim.raw A.cyl (A.run (j,c,n)) (p v,m v,s) :=
    event_eq fairHaar A.cyl _ (live s h n) b
  exact ⟨t,by rw [e]; exact l⟩

end FirstJump.Recovery.MajorBridge
