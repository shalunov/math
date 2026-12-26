import IURowPermutation211
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Data.Nat.Pairing
open MeasureTheory
open scoped ENNReal
namespace IU923
abbrev W := InvariantsUniversality.RowPermutation.Ω
abbrev B := ℕ → ℕ
abbrev Q := ℕ → ℕ → Option Bool

inductive PR where
  | zero | succ | fst | snd
  | pair (f g : PR) | comp (f g : PR) | recn (f g : PR)

def run : PR → ℕ → ℕ
  | .zero, _ => 0
  | .succ, a => a + 1
  | .fst, a => a.unpair.1
  | .snd, a => a.unpair.2
  | .pair f g, a => Nat.pair (run f a) (run g a)
  | .comp f g, a => run f (run g a)
  | .recn f g, a => Nat.rec (motive := fun _ => ℕ) (run f a.unpair.1)
      (fun i z => run g (Nat.pair a.unpair.1 (Nat.pair i z))) a.unpair.2

def pre (z : B) (n : ℕ) := Encodable.encode (List.ofFn fun i : Fin n => z i)
def proj {A : Type} (c : A → B) (P : A → Prop) : Prop :=
  ∃ t : PR, ∀ a, P a ↔ ∃ w : B, ∀ n, run t (Nat.pair (pre (c a) n) (pre w n)) = 0
def light {A : Type} (c : A → B) (P : A → Prop) : Prop :=
  proj c P ∧ proj c (fun a => ¬P a)
def hyp (z : B) := light id (fun w => w = z)
def cq (q : Q) (n : ℕ) : ℕ :=
  match q n.unpair.1 n.unpair.2 with
  | none => 0
  | some b => 1 + b.toNat
def cp (p : W × B) (n : ℕ) := Nat.pair (p.1 n.unpair.1 n.unpair.2).toNat (p.2 n)
def cyl (s : List ℕ) : Set B := {z | ∀ i : Fin s.length, z i = s.get i}
def law (μ : Measure B) :=
  IsProbabilityMeasure μ ∧ light (fun t : List ℕ × ℕ × ℕ => fun _ => Encodable.encode t)
    (fun t => (t.2.1 : ℝ≥0∞) / ((t.2.2 : ℝ≥0∞) + 1) < μ (cyl t.1))

def F (x z : W) := {i | {j | x i j ≠ z i j}.Infinite}.Finite
def legal (q : Q) := ∀ i m, {k | q i (Nat.pair m k) = none}.Infinite
def extendsQ (r q : Q) := ∀ i j b, q i j = some b → r i j = some b
def D (r : Q) (x : W) := ∃ z : W, F x z ∧ ∀ i j b, r i j = some b → z i j = b

def Printed923 : Prop :=
  ∀ (q : Q) (P : W → Set B), legal q → hyp (cq q) →
  (∀ x z, F x z → P x = P z) → light cp (fun p => p.2 ∈ P p.1) →
  ((∃ μ : Measure B, law μ ∧ ∀ x, 0 < μ (P x)) ∨ (∀ x, ¬ IsMeagre (P x)) ∨
    (∀ x, (P x).Nonempty ∧ IsSigmaCompact (P x))) →
  ∃ (r : Q) (y : B), legal r ∧ extendsQ r q ∧ hyp (cq r) ∧ hyp y ∧ ∀ x, D r x → y ∈ P x
end IU923
