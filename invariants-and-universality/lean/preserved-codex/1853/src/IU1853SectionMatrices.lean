import IU1853PositiveFrontier

open Set Function

namespace InvariantsUniversality.Return.CountableSeparation.Milliken.HL

variable {ι : Type}

/-- The actual tree on the levels selected by b. -/
def InTree (b : ℕ → ℕ) (y : BinNode) : Prop := ∃ j, y.length = b j

def DenseAbove (b : ℕ → ℕ) (X : Set BinNode) (t : BinNode) : Prop :=
  ∀ u : BinNode, InTree b u → t <+: u → ∃ y ∈ X, u <+: y

def Somewhere (b : ℕ → ℕ) (X : Set BinNode) : Prop :=
  (∀ y ∈ X, InTree b y) ∧ ∃ t, InTree b t ∧ DenseAbove b X t

def vectorLevel (a : ℕ → ℕ) (k : ℕ) : Set (ι → BinNode) :=
  {x | ∀ i,(x i).length = a k}

def InProduct (M : ι → Set BinNode) (z : ι → BinNode) : Prop := ∀ i,z i ∈ M i

def Extends (x z : ι → BinNode) : Prop := ∀ i,x i <+: z i

def OnLevel (a : ℕ → ℕ) (l : ℕ) (M : ι → Set BinNode) : Prop :=
  ∀ i, ∀ z ∈ M i, z.length = a l

def Covers (a : ℕ → ℕ) (n : ℕ) (M : ι → Set BinNode) : Prop :=
  ∀ i, ∀ u : BinNode, u.length = a n → ∃ z ∈ M i, u <+: z

def CoversAbove (a : ℕ → ℕ) (n : ℕ) (r : ι → BinNode) (M : ι → Set BinNode) : Prop :=
  ∀ i, ∀ u : BinNode, u.length = a n → r i <+: u → ∃ z ∈ M i, u <+: z

/-- Density of the intersection, as a subset of the product. -/
def Hits (a : ℕ → ℕ) (P : (ι → BinNode) → BinNode → Prop)
    (k : ℕ) (y : BinNode) (M : ι → Set BinNode) : Prop :=
  ∀ r ∈ vectorLevel a k, ∃ z, InProduct M z ∧ Extends r z ∧ P z y

/-- The section test at an actual level matrix. E chooses the eligible
matrix levels. The unrestricted test uses E y l = True. -/
def Bad (a : ℕ → ℕ) (P : (ι → BinNode) → BinNode → Prop)
    (E : BinNode → ℕ → Prop) (k n : ℕ) (y : BinNode) : Prop :=
  ∃ l, n ≤ l ∧ E y l ∧ ∃ M, OnLevel a l M ∧ Covers a n M ∧ ¬ Hits a P k y M

def Avoid (a : ℕ → ℕ) (P : (ι → BinNode) → BinNode → Prop)
    (E : BinNode → ℕ → Prop) (n : ℕ) (r : ι → BinNode) (y : BinNode) : Prop :=
  ∃ l, n ≤ l ∧ E y l ∧ ∃ M, OnLevel a l M ∧ CoversAbove a n r M ∧
    ∀ z, InProduct M z → ¬ P z y

/-- Exactly the conclusion of 3.15 when all levels are eligible. -/
def SectionConclusion (a b : ℕ → ℕ) (P : (ι → BinNode) → BinNode → Prop)
    (E : BinNode → ℕ → Prop) (k : ℕ) (X : Set BinNode) : Prop :=
  ∃ n, ∃ Y ⊆ X, Somewhere b Y ∧ ∀ y ∈ Y, ¬ Bad a P E k n y

/-- Normalized read (*) on the first schedule at the successor
of the section's rank on the second schedule. -/
def Normalized (a b : ℕ → ℕ) (P : (ι → BinNode) → BinNode → Prop) : Prop :=
  ∀ j y, List.length y = b j → ∀ l, j < l → ∀ z ∈ vectorLevel a l,
    P z y ↔ P (fun i => (z i).take (a (j+1))) y

def Tall (b : ℕ → ℕ) (y : BinNode) (l : ℕ) : Prop := y.length < b l

theorem vectorLevel_finite [Finite ι] (a : ℕ → ℕ) (k : ℕ) :
    (vectorLevel (ι := ι) a k).Finite := by
  let f (x : ι → Front (a k)) := fun i => (x i).val
  exact (finite_range f).subset fun x hx => ⟨fun i => ⟨x i,hx i⟩,rfl⟩

#print axioms vectorLevel_finite

end InvariantsUniversality.Return.CountableSeparation.Milliken.HL
