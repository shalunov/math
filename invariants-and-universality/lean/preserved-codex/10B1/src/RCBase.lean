import IUGregoryActualPosetROCore
import IUGregoryActualEnumerationBooleanCore
import JPCube
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.FunProp
open Set Function Filter MeasureTheory
open scoped ENNReal Classical
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.GregoryFragment (ValueList EnumerationTest)
open InvariantsUniversality.HomogeneousHost
open EastonGround
noncomputable section
namespace InvariantsUniversality.RandomCollapse10B1

/-- No distinctness restriction. The stronger condition appends a finite tail. -/
def Collapse := List Cantor
def entries (p : Collapse) : List Cantor := p

instance : Preorder Collapse where
  le q p := ∃ t : List Cantor, entries q = (entries p) ++ t
  le_refl p := ⟨[], (List.append_nil _).symm⟩
  le_trans := by
    rintro a b c ⟨t,ht⟩ ⟨u,hu⟩
    exact ⟨u ++ t, by rw [ht,hu,List.append_assoc]⟩

abbrev RO := EastonGround.PosetRO Collapse
abbrev TapeName := ℕ → RO

def stores (p : Collapse) (i : ℕ) (r : Cantor) := (entries p)[i]? = some r

theorem stores_mono {p q : Collapse} {i : ℕ} {r : Cantor} (hp : stores p i r)
    (le : q ≤ p) : stores q i r := by
  obtain ⟨t,eq⟩ := le
  unfold stores at *
  rw [eq,List.getElem?_append_left (List.getElem?_eq_some_iff.mp hp).choose]
  exact hp

def commits (i k : ℕ) : Set Collapse := {p | ∃ r, stores p i r ∧ r k = true}

def matrix (i k : ℕ) : RO :=
  regularOpenOfLower (commits i k) (by
    rintro p q h ⟨r,hr,hk⟩
    exact ⟨r,stores_mono hr h,hk⟩)

def x : TapeName := fun k => matrix k.unpair.1 k.unpair.2

def bit (n : ℕ) : Set Cantor := {r | r n = true}

theorem bit_meas (n : ℕ) : MeasurableSet (bit n) :=
  ((measurable_pi_apply n : Measurable (fun a : Cantor => a n)).eq_const true).setOf

/-- Only the values on Borel sets are used. -/
def val (V : ℕ → TapeName) (A : Set ValueList) : RO :=
  if h : MeasurableSet A then
    enumerationBooleanValue V (EnumerationTest.exists_code_of_borel h).choose
  else ⊥

def ev (z : TapeName) (A : Set Cantor) : RO := val (fun _ => z) ((· 0) ⁻¹' A)

def applyName (f : Cantor → Cantor) (z : TapeName) : TapeName :=
  fun n => ev z (f ⁻¹' bit n)

def y (f : Cantor → Cantor) : TapeName := applyName f x

def duo {α : Type} (a b : α) (i : ℕ) : α := if i = 0 then a else b

def pairEv (a b : TapeName) (A : Set (Cantor × Cantor)) : RO :=
  val (duo a b) ((fun t : ValueList => (t 0,t 1)) ⁻¹' A)

def randomBoolean (ρ : Measure Cantor) (z : TapeName) : RO :=
  ⨅ A : {A : Set Cantor // MeasurableSet A ∧ ρ A = 0}, (ev z A.val)ᶜ

def ClosedBA (S : Set RO) : Prop :=
  (∀ a ∈ S, aᶜ ∈ S) ∧ (∀ U ⊆ S, sSup U ∈ S)

def generated (z : TapeName) : Set RO :=
  {a | ∀ S : Set RO, ClosedBA S → (∀ i, z i ∈ S) → a ∈ S}

def generatedY (f : Cantor → Cantor) : Set RO := generated (y f)

def Atomless (S : Set RO) : Prop :=
  ∀ a ∈ S, a ≠ ⊥ → ∃ b ∈ S, b ≠ ⊥ ∧ b < a

/-- Partial equivalences use Borel totalizations on the two complements. -/
structure Branch where
  e : PartialEquiv Cantor Cantor
  dom : MeasurableSet e.source
  ran : MeasurableSet e.target
  fwd : Measurable e
  inv : Measurable e.symm

def component (ρ : Measure Cantor) (b : Branch) :=
  (ρ.restrict b.e.source).map b.e

def weight (n : ℕ) : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) ^ (n+1)

def mix (ρ : Measure Cantor) (φ : ℕ → Branch) :=
  Measure.sum fun n => weight n • component ρ (φ n)

def xi (ρ : Measure Cantor) (φ : ℕ → Branch) :=
  ((mix ρ φ) univ)⁻¹ • mix ρ φ

end InvariantsUniversality.RandomCollapse10B1
