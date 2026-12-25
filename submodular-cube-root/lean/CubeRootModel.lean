import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
Definitions for the Lean 4.35.0 statement draft, "Cube-root approximation and
learning of monotone submodular functions", shalunov/math at
0203c4bdf5d21fbee8356132db892eeb83cf0347, submodular-cube-root/cube-root-learning.tex.
The numbered targets are in CubeRootTargets. The stack instructions and codecs
below specify the cost models. They are choices of representation.
-/

noncomputable section
open scoped Classical
open MeasureTheory

namespace CubeRoot

abbrev X (n : ℕ) := Finset (Fin n)
abbrev Rows (K : Type) (n : ℕ) := List (X n × K)
abbrev Fitter (K : Type) := (n : ℕ) → Rows K n → Rows K n

def root (x : ℝ) : ℝ := x ^ (1 / 3 : ℝ)
def k (n : ℕ) : ℕ := ⌈root n⌉₊

def Target {n : ℕ} (f : X n → ℝ) : Prop :=
  f ∅ = 0 ∧ Monotone f ∧
  ∀ A B, f (A ∪ B) + f (A ∩ B) ≤ f A + f B

def cover {n : ℕ} (w : X n → ℝ) (A : X n) : ℝ :=
  ∑ E : X n, if Disjoint A E then 0 else w E

/- A fixed finite program, with a finite set of stack indices mentioned in
   its code. The first stack holds the input, the second receives the output.
   Each instruction takes one step. Only the real model enables field operations.
   In bit mode every reachable cell is a bit, including all scratch cells. -/
namespace Machine

abbrev Word := List ℝ
abbrev Stacks := ℕ → Word
abbrev State := ℕ × Stacks

inductive Arith where
  | add | sub | mul | div

def evalOp (op : Arith) (x y : ℝ) : ℝ :=
  match op with
  | .add => x + y
  | .sub => x - y
  | .mul => x * y
  | .div => x / y

inductive Instr where
  | halt
  | push (b : Bool) (dst pc : ℕ)
  | copy (src dst pc : ℕ)
  | pop (src pc : ℕ)
  | empty (src yes no : ℕ)
  | le (i j yes no : ℕ)
  | fieldOp (op : Arith) (i j dst pc : ℕ)

abbrev Program := List Instr

def step (allowField : Bool) (P : Program) (c : State) : State :=
  let s := c.2
  let top := fun (i : ℕ) => (s i).headD 0
  let put := fun (i : ℕ) (xs : Word) (pc : ℕ) => (pc, Function.update s i xs)
  match P[c.1]? with
  | none => c
  | some .halt => c
  | some (.push b j pc) => put j ((if b then 1 else 0) :: s j) pc
  | some (.copy i j pc) => put j (top i :: s j) pc
  | some (.pop i pc) => put i (s i).tail pc
  | some (.empty i y z) => (if (s i).isEmpty then y else z, s)
  | some (.le i j y z) => (if top i ≤ top j then y else z, s)
  | some (.fieldOp op i j dst pc) =>
    if allowField then put dst (evalOp op (top i) (top j) :: s dst) pc else c

def Runs (allowField : Bool) (P : Program) (input output : Word) (budget : ℕ) : Prop :=
  ∃ t : ℕ, t ≤ budget ∧
    let init : State := (0, fun i => if i = 0 then input else [])
    let last := (step allowField P)^[t] init
    P[last.1]? = some Instr.halt ∧ last.2 1 = output

def unary (m : ℕ) : Word := List.replicate m 1 ++ [0]

def natCode (m : ℕ) : Word :=
  let bits := Nat.digits 2 m
  unary bits.length ++ bits.map (fun b => (b : ℝ))

def ratCode (q : ℚ) : Word :=
  (if q.num < 0 then 1 else 0) :: (natCode q.num.natAbs ++ natCode q.den)

def mask {n : ℕ} (A : X n) : Word :=
  List.ofFn (fun i : Fin n => if i ∈ A then (1 : ℝ) else 0)

end Machine

structure Model (K : Type) where
  value : K → ℝ
  code : K → Machine.Word
  allowField : Bool

def exactReal : Model ℝ := ⟨id, fun x => [x], true⟩
def rationalBits : Model ℚ := ⟨fun q => (q : ℝ), Machine.ratCode, false⟩

variable {K : Type} {n : ℕ}

def encode (M : Model K) (xs : Rows K n) : Machine.Word :=
  xs.flatMap (fun r => Machine.mask r.1 ++ M.code r.2)

def evalCover (M : Model K) (out : Rows K n) (A : X n) : ℝ :=
  (out.map (fun r => if Disjoint A r.1 then 0 else M.value r.2)).sum

/-- The target only witnesses the promise. The program receives the dimension
and the labeled list, including duplicates and zeros. It writes every atom. -/
def PolyFit (M : Model K) (F : Fitter K) (a : ℝ) : Prop :=
  ∃ P : Machine.Program, ∃ C d : ℕ, ∀ n : ℕ, 1 ≤ n →
    ∀ f : X n → ℝ, Target f → ∀ S : Rows K n,
    (∀ r ∈ S, M.value r.2 = f r.1) →
      let input := Machine.unary n ++ encode M S
      let out := F n S
      Machine.Runs M.allowField P input (encode M out) (C * (input.length + 1) ^ d) ∧
      (∀ r ∈ out, 0 ≤ M.value r.2) ∧
      ∀ r ∈ S, f r.1 ≤ evalCover M out r.1 ∧
        evalCover M out r.1 ≤ a * (k n : ℝ) * f r.1

/- Sections 9–11. The sample and test probabilities use the very same law.
   For encoded inputs only the support must have representable labels. -/
structure Law (n : ℕ) where
  mass : X n → ℝ
  nonneg : ∀ A, 0 ≤ mass A
  total : ∑ A, mass A = 1

def Labels (M : Model K) (D : Law n) (f : X n → ℝ) (y : X n → K) : Prop :=
  ∀ A, 0 < D.mass A → M.value (y A) = f A

def prob (D : Law n) (E : X n → Prop) : ℝ :=
  ∑ A : X n, if E A then D.mass A else 0

def iidMean (D : Law n) (m : ℕ) (v : (Fin m → X n) → ℝ) : ℝ :=
  ∑ s : Fin m → X n, (∏ i : Fin m, D.mass (s i)) * v s

def iidProb (D : Law n) (m : ℕ) (E : (Fin m → X n) → Prop) : ℝ :=
  iidMean D m (fun s => if E s then 1 else 0)

def labeled {m : ℕ} (y : X n → K) (s : Fin m → X n) : Rows K n :=
  List.ofFn (fun i => (s i, y (s i)))

/-- Least odd integer at least 1000 log(200/ε) on the parameter domain. -/
def clocks (ε : ℝ) : ℕ := 2 * ⌈(1000 * Real.log (200 / ε) - 1) / 2⌉₊ + 1

def samples (n : ℕ) (ε η : ℝ) : ℕ :=
  let a : ℝ := clocks ε
  ⌈(20 / ε) * (2 * (n : ℝ) * a * Real.log (200 * Real.exp 1 * a / ε) +
    Real.log (2 / η))⌉₊

def SampleOrder : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ ε η : ℝ,
    ε ∈ Set.Ioo (0 : ℝ) 1 → η ∈ Set.Ioo (0 : ℝ) 1 →
    (samples n ε η : ℝ) ≤
      C * ((n : ℝ) * (Real.log (2 / ε)) ^ 2 + Real.log (1 / η)) / ε

/- Sections 12–13. The rank axioms on a finite ground set are
   normalization, monotonicity, submodularity and integral ranks in [0, |A|]. -/
def Rank (f : X n → ℝ) : Prop :=
  Target f ∧ ∀ A, ∃ r : ℕ, r ≤ A.card ∧ f A = (r : ℝ)

def PolynomialBound (p : ℕ → ℕ) : Prop :=
  ∃ C d : ℕ, ∀ n, p n ≤ C * (n + 1) ^ d

def AtRate (hard : ℕ → ℝ → Prop) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n →
    ∀ a : ℝ, 1 ≤ a → a < c * root ((n : ℝ) / Real.log n) → hard n a

def HardCoverage (n : ℕ) (a : ℝ) : Prop :=
  ∃ f : X n → ℝ, Rank f ∧ ∀ w : X n → ℝ, (∀ E, 0 ≤ w E) →
    ¬ (∀ A, f A ≤ cover w A ∧ cover w A ≤ a * f A)

def HardSketch (n b : ℕ) (a : ℝ) : Prop :=
  ∀ decode : List Bool → X n → ℝ, ∃ f : X n → ℝ, Rank f ∧
    ∀ bits : List Bool, bits.length ≤ b →
      ¬ (∀ A, decode bits A ≤ f A ∧ f A ≤ a * decode bits A)

/-- A learner may randomize over arbitrary real-valued hypotheses.
The input is a tuple of labeled draws. These laws can depend on that tuple. -/
abbrev Learner (n m : ℕ) :=
  (Fin m → X n × ℝ) → Measure (X n → ℝ)

def errorMass (D : Law n) (f g : X n → ℝ) (a : ℝ) : ℝ :=
  prob D (fun A => ¬ (g A ≤ f A ∧ f A ≤ a * g A))

def HardLearning (n b : ℕ) (a : ℝ) : Prop :=
  ∃ D : Law n,
    (∀ A B, 0 < D.mass A → 0 < D.mass B → D.mass A = D.mass B) ∧
    ∀ m : ℕ, m ≤ b → ∀ L : Learner n m, (∀ z, IsProbabilityMeasure (L z)) →
    ∃ f : X n → ℝ, Rank f ∧
      (1 / 8 : ℝ) ≤ iidMean D m (fun s =>
        ((L (fun i => (s i, f (s i)))) {g | 1 / 4 < errorMass D f g a}).toReal)

end CubeRoot
end
