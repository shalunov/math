import RawFamily
import IU1637Cohen

/-!
§16.3.5. Boolean-valued semantics over the public two-tier preparation.
The ordinal rosters, names and partitions are those of §§16.3.2, 17.7.1.
The row union is interpreted in the completion of the WHOLE order.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

noncomputable section
universe u
namespace IU1635
open Cardinal Order Set Ordinal EastonGround EastonBV EastonBV.Name LockedRows
open DeltaCount (Stage)

structure Hyp (Λ θ ν : Cardinal.{u}) : Prop where
  gch : ∀ κ : Cardinal.{u}, ℵ₀ ≤ κ → (2 : Cardinal) ^ κ = succ κ
  reg : ν.IsRegular
  next : Λ = succ ν
  large : Λ < θ
  power : θ ^ Λ = θ

/-- Stronger is smaller. An occupied empty lower row need not yet be
occupied upstairs. Locks are imposed separately on both components. -/
abbrev Q (Λ θ ν : Cardinal.{u}) :=
  {p : Row (Stage θ) (Stage Λ) Λ × Row (Stage θ) (Stage Λ) ν //
    ∀ a, p.2.value a ⊆ p.1.value a}

abbrev Prep (θ ν : Cardinal.{u}) := CoherentRows (Stage θ) ν
abbrev Add (Λ : Cardinal.{u}) :=
  IU1637Cohen.Cond ℵ₀ (Stage Λ × Stage (ℵ₀ : Cardinal.{u}))
abbrev WithReals (Λ θ ν : Cardinal.{u}) := Add Λ × Q Λ θ ν

variable {Λ θ ν : Cardinal.{u}}

theorem sameCarrier : Q (succ ν) θ ν = Prep θ ν := rfl

theorem order_iff (p q : Q Λ θ ν) :
    q ≤ p ↔ q.val.1 ≤ p.val.1 ∧ q.val.2 ≤ p.val.2 := Iff.rfl

def topBit (a : Stage θ) (x : Stage (succ ν)) : PosetRO (Prep θ ν) :=
  Heyting.Regular.toRegular
    ⟨{p : Prep θ ν | x ∈ p.val.1.value a}, fun _ _ h hx => value_mono h.1 a hx⟩

def F (a : Stage θ) : Name (PosetRO (Prep θ ν)) :=
  .sup (Stage (succ ν)) (fun i => check (ordLabel (succ ν).ord i)) (topBit a)

def A (a : Stage θ) : Name (PosetRO (Prep θ ν)) :=
  .sup (Stage (succ ν)) (fun i => check (ordLabel (succ ν).ord i)) (pairWord a)

abbrev trimmed (a : Stage θ) : Name (PosetRO (Prep θ ν)) := stationaryRowName a

theorem F_read (a : Stage θ) (x : Stage (succ ν)) :
    mem (check (ordLabel (succ ν).ord x)) (F a) = topBit a x :=
  ground_indicator_read _ (ordLabel_inj _) _ _

theorem A_read (a : Stage θ) (x : Stage (succ ν)) :
    mem (check (ordLabel (succ ν).ord x)) (A a) = pairWord a x :=
  ground_indicator_read _ (ordLabel_inj _) _ _

variable (P : Type u) [Preorder P]
local notation "B" => PosetRO P
local notation "N" => Name B

/-- The two usual tests for preservation, with all well-founded graph
names and all old ordinals as in §17.7.1. Finite cardinals are absolute. -/
def Preserves : Prop :=
  (∀ κ : Cardinal.{u}, ℵ₀ ≤ κ → (cardinalCollapseTruth κ : B) = ⊥) ∧
  (∀ a : Ordinal.{u}, (ordinalCofinalityDropTruth a : B) = ⊥)

def sameBits {X : Type u} (f g : X → B) : B := ⨅ i, biimp (f i) (g i)

/-- All subsets of a checked roster are read by their membership bits.
The upper list covers locally (the index may vary with the generic).
Every shorter list misses a named subset outright. -/
def PowerEq (κ θ : Cardinal.{u}) : Prop :=
  (∃ f : Stage θ → Stage κ → B, ∀ g : Stage κ → B, (⨆ i, sameBits P g (f i)) = ⊤) ∧
  ∀ (μ : Cardinal.{u}), μ < θ → ∀ f : Stage μ → Stage κ → B,
    ∃ g : Stage κ → B, ∀ i, sameBits P g (f i) = ⊥

def Powers (Λ θ ν : Cardinal.{u}) := PowerEq P ν θ ∧ PowerEq P Λ θ

def ladderSet (Λ ν : Cardinal.{u}) :=
  {s : Stage ν → Stage Λ | StrictMono s ∧ ∀ i, IsSuccLimit (s i)}

/-- The same concrete family may be used in every continuation. -/
def Guesses (Λ ν : Cardinal.{u}) (D : Set (Stage ν → Stage Λ)) : Prop :=
  #D = Λ ∧ D ⊆ ladderSet Λ ν ∧ ∀ C : N,
    let f := fun z : Stage Λ => mem (check (ordLabel Λ.ord z)) C
    clubValue f ≤ ⨆ s : D, ⨅ i, f (s.val i)

abbrev Label (Λ : Cardinal.{u}) := IU1632.Index B (Stage Λ)

/-- Binary guests are allowed independent (arbitrary, possibly
non-injective) named labels on the two axes. -/
def represents (Λ ν : Cardinal.{u}) (G : Stage Λ → Stage ν → B)
    (H : N) (r : Stage Λ → Label P Λ) (t : Stage ν → Label P Λ) : B :=
  ⨅ x, ⨅ y, ⨅ i, ⨅ j, ((r x).piece i ⊓ (t y).piece j) ⇨
    biimp (G x y) (checkedGraphRead Λ.ord Λ.ord H i j)

def Tables (Λ θ ν : Cardinal.{u}) : Prop :=
  (∃ H : Stage θ → N, ∀ G : Stage Λ → Stage ν → B,
    (⨆ i, ⨆ r, ⨆ t, represents P Λ ν G (H i) r t) = ⊤) ∧
  ∀ (μ : Cardinal.{u}), μ < θ → ∀ H : Stage μ → N,
    ∃ G : Stage Λ → Stage ν → B,
      ∀ i r t, represents P Λ ν G (H i) r t = ⊥

/-- Every actual guest, including guests that are graphs only below
the local truth value c, embeds inducedly in the specified host. -/
def Universal (Λ : Cardinal.{u}) (H : BooleanSimpleGraph B (Stage Λ)) : Prop :=
  let l := ordLabel Λ.ord
  ∀ (X : N) (c : B), c ≤ sub X (check (groundPairs l)) →
    (∀ x y, c ⊓ checkedGraphRead Λ.ord Λ.ord X x y =
      c ⊓ checkedGraphRead Λ.ord Λ.ord X y x) →
    (∀ x, c ⊓ checkedGraphRead Λ.ord Λ.ord X x x = ⊥) →
    ∃ G : BooleanSimpleGraph B (Stage Λ), c ≤ beq X (G.readGraph l) ∧
      c ≤ ⨆ Z, namedEmbeddingValue l G H Z

def Preparation (Λ θ ν : Cardinal.{u}) : Prop :=
  #(Q Λ θ ν) = θ ∧ SparseSpectrum.ClosedBelow ν (Q Λ θ ν) ∧
    DeltaCount.ChainCondition (succ Λ) (@SparseNames.Compatible (Q Λ θ ν) _) ∧
    Preserves (Q Λ θ ν) ∧ Powers (Q Λ θ ν) Λ θ ν ∧
    Guesses (Q Λ θ ν) Λ ν (ladderSet Λ ν)

def Negative (Λ θ ν : Cardinal.{u}) : Prop :=
  Tables (Q Λ θ ν) Λ θ ν ∧ Tables (WithReals Λ θ ν) Λ θ ν ∧
    Powers (WithReals Λ θ ν) Λ θ ν

end IU1635
