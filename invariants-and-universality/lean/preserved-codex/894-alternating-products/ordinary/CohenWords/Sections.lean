import CohenWords.Program
import CohenWords.Rule
open Set MeasureTheory
open scoped ENNReal Classical
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape Word tapePrefix prefix_length rawCylinder)
open InvariantsUniversality.Chapter8.MissingMass (join split_join)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open RR.Enum
open Filter
noncomputable section
namespace CohenWords
local notation "R" => ActualTotalRecursiveIn
local notation "D" => ActualDegrees
local notation "δ" => actualDegree
local infixl:65 " ⊔ₜ " => fun x y => join (x,y)
local infix:50 " ≤ₜ " => ActualTuringLe
set_option maxHeartbeats 2500000
set_option maxRecDepth 4400
variable {A B G Z V S W T X Y : Tape}

open FirstJump.Prescribed (Fits fits_self cover fits_mask tape_eq)
variable {P Q : Tape → ℕ → Prop} {f g : ℕ → ℕ} {U : Tape → ℕ → ℕ → Prop}

open Letter
open InvariantsUniversality.Chapter8.ClassHitTests (rawCylinder_at rawCylinder_open)
open InvariantsUniversality.Chapter8.MissingMass (join_continuous)
variable {Tst : ℕ → ℕ → Prop} {i w n j : ℕ}

def win (w : ℕ) := {r | Fits r w}
theorem win_eq (w : ℕ) : win w = rawCylinder (tapePrefix w.unpair.2.testBit w.unpair.1) := by
  rw [rawCylinder_at]
  ext x
  exact ⟨fun h => PiNat.mem_cylinder_iff.mpr fun i u => tape_eq (h i u),
    fun h i u => congrArg Bool.toNat (PiNat.mem_cylinder_iff.mp h i u)⟩
theorem win_open (w : ℕ) : IsOpen (win w) := by rw [win_eq]; exact rawCylinder_open _
theorem win_mass (w : ℕ) : fairHaar.real (win w) = ((2:ℝ)^w.unpair.1)⁻¹ := by
  rw [win_eq,word_mass,prefix_length]

theorem Opens.topology (p : Opens A P) (i : ℕ) : IsOpen {r | P r i} := by
  obtain ⟨E,_,u⟩ := p
  rw [show {r | P r i} = ⋃ w, ⋃ (_ : E (Nat.pair i w)), win w from by
    ext; simp only [mem_ofPred_eq,u,mem_iUnion,win];grind]
  exact isOpen_iUnion fun w => isOpen_iUnion fun _ => win_open w

def Accepted (l : Letter) (w : ℕ) (p : Tape → Prop) :=
  match l with
  | C => ∃ y, Fits y w ∧ p y
  | L => fairHaar (win w) < 2 * fairHaar {y | Fits y w ∧ p y}

def High (l : Letter) (w : ℕ) (p : Tape → Prop) :=
  match l with
  | C => ∀ᶠ y in residual Tape, Fits y w → p y
  | L => 100 * fairHaar {y | Fits y w ∧ ¬ p y} < fairHaar (win w)

theorem hit_high {l : Letter} {p q : Tape → Prop} (u : Accepted l w p)
    (v : High l w q) (o : IsOpen {y | p y}) : ∃ y, Fits y w ∧ p y ∧ q y := by
  cases l with
  | C =>
    have d : Dense {y | Fits y w → q y} := dense_of_mem_residual v
    obtain ⟨y,⟨a,b⟩,g⟩ := d.inter_open_nonempty _ ((win_open w).inter o) u
    exact ⟨y,a,b,g a⟩
  | L =>
    by_contra t
    have h : {y | Fits y w ∧ p y} ⊆ {y | Fits y w ∧ ¬ q y} :=
      fun y h => ⟨h.1,fun e => t ⟨y,h.1,h.2,e⟩⟩
    have a : fairHaar (win w) < 2 * fairHaar {y | Fits y w ∧ p y} := u
    exact a.not_ge ((show 2 * fairHaar {y | Fits y w ∧ p y} ≤
      100 * fairHaar {y | Fits y w ∧ ¬ q y} from
      mul_le_mul' (by norm_num) (measure_mono h)).trans (le_of_lt v))

/-- At a bounded stage we use only those enumerated cylinders witnessed by
this stage. Both input tapes are read below the same bound. -/
def SeenAt (Tst : ℕ → ℕ → Prop) (x : Tape) (i w n : ℕ) (y : Tape) :=
  w.unpair.1 ≤ n ∧ Fits y w ∧
    ∃ u < n, ∃ t < n, Tst (Nat.pair i u) t ∧ Fits (x ⊔ₜ y) u

theorem bounded_reads {x x' y y' : Tape}
    (h : ∀ j < n, x j = x' j) (k : ∀ j < n, y j = y' j)
    (q : SeenAt Tst x i w n y) : SeenAt Tst x' i w n y' := by
  obtain ⟨l,b,u,g,t,d,e,v⟩ := q
  refine ⟨l,fun j z => (congrArg Bool.toNat (k j (z.trans_le l))).symm.trans (b j z),
    u,g,t,d,e,fun j z => ?_⟩
  have r := (Nat.div_le_self j 2).trans_lt (z.trans ((Nat.unpair_left_le u).trans_lt g))
  have p : (x ⊔ₜ y) j = (x' ⊔ₜ y') j := by
    simp only [InvariantsUniversality.Chapter8.MissingMass.join,h (j/2) r,k (j/2) r]
  exact (congrArg Bool.toNat p).symm.trans (v j z)

def chunk (Tst : ℕ → ℕ → Prop) (x : Tape) (i w n : ℕ) :=
  tiles n (SeenAt Tst x i w n)
theorem chunk_iff (x y : Tape) (i w n : ℕ) :
    y ∈ (chunk Tst x i w n).carrier ↔ SeenAt Tst x i w n y :=
  tiles_mem (fun _ _ e => bounded_reads (fun _ _ => rfl) e) _

theorem chunk_eq {x x' : Tape} (h : ∀ j < n, x j = x' j) :
    chunk Tst x i w n = chunk Tst x' i w n := by
  exact congrArg (tiles n) (funext fun y => propext
    ⟨bounded_reads h (fun _ _ => rfl),bounded_reads (fun j z => (h j z).symm) (fun _ _ => rfl)⟩)

theorem chunk_mono (Tst : ℕ → ℕ → Prop) (x : Tape) (i w : ℕ) :
    Monotone (fun n => (chunk Tst x i w n).carrier) := by
  intro n m h y z
  obtain ⟨l,b,u,g,t,d,e⟩ := (chunk_iff _ _ _ _ _).mp z
  exact (chunk_iff _ _ _ _ _).mpr ⟨l.trans h,b,u,g.trans_le h,t,d.trans_le h,e⟩

def Shows (Tst : ℕ → ℕ → Prop) (P : Tape → ℕ → Prop) :=
  ∀ x i, P x i ↔ ∃ u, Fits x u ∧ ∃ t, Tst (Nat.pair i u) t
theorem Opens.stages (p : Opens A P) :
    ∃ E : ℕ → ℕ → Prop, Check (tapeOracle A) (fun i => E i.unpair.1 i.unpair.2) ∧ Shows E P := by
  obtain ⟨_,⟨E,d,l⟩,k⟩ := p
  exact ⟨E,d,fun x i => by simp only [k,l]⟩

theorem section_union (x : Tape) (i w : ℕ) (p : Shows Tst P) :
    {y | Fits y w ∧ P (x ⊔ₜ y) i} = ⋃ n, (chunk Tst x i w n).carrier := by
  ext y
  simp only [mem_ofPred_eq,p _ _,mem_iUnion,chunk_iff,SeenAt]
  constructor
  · rintro ⟨a,u,b,t,d⟩
    exact ⟨w.unpair.1+u+t+1,by omega,a,u,by omega,t,by omega,d,b⟩
  rintro ⟨_,_,a,u,_,t,_,d,b⟩
  exact ⟨a,u,b,t,d⟩

end CohenWords
