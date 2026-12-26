import IU1637Cohen
import IUPrintedSmallForcing1771

/-!
# Shared interface for the omitted-coordinate lemma

Printed §16.3.7, uni:cap:omitted-coordinate, lines 3429–3456 of
shalunov/math 6fcbf322f7427c66d562949b1380a8b2cf5c36c9.
The Boolean values are in the regular-open completion of the given poset.
The two labels of a square are independent total ordinal names.
-/

set_option autoImplicit false
set_option warningAsError true

universe u
namespace IU1637
open Cardinal Order Set EastonGround IU1637Cohen
variable {P : Type u} [Preorder P] {ρ lam κ θ : Cardinal.{u}} {M : Type u}

/-- The retained condition keeps the full condition possible in the quotient. -/
def Reduces (Q : Set P) (q : Q) (p : P) : Prop :=
  ∀ r : Q, r ≤ q → SparseNames.Compatible r.val p

structure Complete (Q : Set P) : Prop where
  reflectCompat : ∀ q r : Q, SparseNames.Compatible q.val r.val → SparseNames.Compatible q r
  reduction : ∀ p : P, ∃ q : Q, Reduces Q q p

/-- Interpret a retained Boolean value in the original completion. -/
noncomputable def interpret (Q : Set P) (a : PosetRO (↥Q)) : PosetRO P :=
  ⨆ q : {q : Q // condition q ≤ a}, condition q.val.val

def Readable (Q : Set P) (b : PosetRO P) : Prop :=
  ∃ a : PosetRO (↥Q), interpret Q a = b

/-- Retained truth that some condition in the quotient forces b. -/
noncomputable def quotientPossible (Q : Set P) (b : PosetRO P) : PosetRO (↥Q) :=
  ⨆ p : {p : P // condition p ≤ b}, ⨆ q : {q : Q // Reduces Q q p.val}, condition q.val

abbrev Table (P : Type u) [Preorder P] (c : Cardinal.{u}) :=
  Carrier c → Carrier c → PosetRO P

abbrev Words (P : Type u) [Preorder P] (ρ θ : Cardinal.{u}) :=
  Carrier θ → Carrier (succ ρ) → Carrier ρ → PosetRO P

structure Labels (P : Type u) [Preorder P] (a b : Cardinal.{u}) where
  cell : Carrier a → Carrier b → PosetRO P
  total : ∀ i, (⨆ k, cell i k) = ⊤
  unique : ∀ i k l, k ≠ l → Disjoint (cell i k) (cell i l)

/-- Size of each member is bounded by κ. The test radius is λ. -/
def GroundWordCover (θ κ lam : Cardinal.{u}) (M : Type u) : Prop :=
  ∃ S : M → Set (Carrier θ), (∀ m, #(S m) ≤ κ) ∧
    ∀ T : Set (Carrier θ), #T ≤ lam → ∃ m, T ⊆ S m

noncomputable def cover (θ κ lam : Cardinal.{u}) : Cardinal.{u} :=
  sInf {c : Cardinal.{u} | ∃ M : Type u, #M = c ∧ GroundWordCover θ κ lam M}

def Preserves (P : Type u) [Preorder P] : Prop :=
  ∀ c : Cardinal.{u}, ℵ₀ ≤ c →
    (EastonBV.cardinalCollapseTruth c : PosetRO P) = ⊥

def Split (W : Words P ρ θ) (S : Set (Word ρ θ)) (Q : Set P) : Prop :=
  ∀ y j, (y, j) ∉ S → ∀ p : P, ∃ r : Carrier ρ, ∃ p₀ p₁ : P,
    p₀ ≤ p ∧ p₁ ≤ p ∧ condition p₀ ≤ (W y j r)ᶜ ∧ condition p₁ ≤ W y j r ∧
    ∃ q : Q, Reduces Q q p₀ ∧ Reduces Q q p₁

/-- One fixed host support. Each probe map adds a bounded set of words.
The enlarged subforcing interprets both names simultaneously. -/
structure Retention (W : Words P ρ θ) (H : Table P κ) (S : Set (Word ρ θ)) : Prop where
  small : #S ≤ κ
  host : ∃ Q : Set P, Complete Q ∧ (∀ k l, Readable Q (H k l)) ∧ Split W S Q ∧
    ∀ G : Labels P ρ κ, ∃ U : Set (Word ρ θ), #U ≤ ρ ∧
      ∃ D : Set P, Q ⊆ D ∧ Complete D ∧ (∀ k l, Readable D (H k l)) ∧
        (∀ r l, Readable D (G.cell r l)) ∧ Split W (S ∪ U) D

def Supports (W : Words P ρ θ) (H : M → Table P κ) : Prop :=
  ∀ m, ∃ S : Set (Word ρ θ), Retention W (H m) S

noncomputable def trace (H : Table P κ) (G : Labels P ρ κ)
    (k : Carrier κ) (r : Carrier ρ) : PosetRO P :=
  ⨆ l, G.cell r l ⊓ H k l

noncomputable def appears (w : Carrier ρ → PosetRO P)
    (H : Table P κ) (G : Labels P ρ κ) : PosetRO P :=
  ⨆ k, ⨅ r, LockedRows.biimp (w r) (trace H G k r)

def Eludes (Q : Set P) (w : Carrier ρ → PosetRO P)
    (H : Table P κ) (G : Labels P ρ κ) : Prop :=
  appears w H G = ⊥ ∧ quotientPossible Q (appears w H G) = ⊥

noncomputable def matchesTable (A : Table P lam) (H : Table P κ)
    (F G : Labels P lam κ) : PosetRO P :=
  ⨅ i, ⨅ j, ⨅ k, ⨅ l, (F.cell i k ⊓ G.cell j l) ⇨ LockedRows.biimp (A i j) (H k l)

/-- Coverage at a single nonzero condition. The host and both maps
may be chosen on further refinements and may vary with the guest. -/
def Covers (lam : Cardinal.{u}) (p : P) (H : M → Table P κ) : Prop :=
  ∀ A : Table P lam, condition p ≤ ⨆ m, ⨆ F, ⨆ G, matchesTable A (H m) F G

def Lower (P : Type u) [Preorder P] (θ κ lam : Cardinal.{u}) (M : Type u) : Prop :=
  GroundWordCover θ κ lam M ∧ cover θ κ lam ≤ #M ∧
    (EastonBV.cardinalCollapseTruth (cover θ κ lam) : PosetRO P) = ⊥

/-- The general head, with the host and word names in the same forcing. -/
def OmittedCoordinate (P : Type u) [Preorder P] (ρ lam κ θ : Cardinal.{u}) : Prop :=
  ρ.IsRegular → Radii ρ lam κ θ → Preserves P →
  ∀ (W : Words P ρ θ) (M : Type u) (H : M → Table P κ),
    Supports W H → ∀ p : P, Covers lam p H → Lower P θ κ lam M

/-- The last sentence of the lemma. Columns are literally θ many. -/
def AddLower (ρ lam κ θ : Cardinal.{u}) : Prop :=
  ρ.IsRegular → Radii ρ lam κ θ → ρ ^< ρ = ρ →
  ∀ (M : Type u) (H : M → Table (AddPoset ρ θ) κ) (p : AddPoset ρ θ),
    Covers lam p H → Lower (AddPoset ρ θ) θ κ lam M

end IU1637
