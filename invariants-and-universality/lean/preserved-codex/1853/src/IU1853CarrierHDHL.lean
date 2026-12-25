import IU1853SectionTerminal
import IU1853SectionDepthCheck

open Set Function

namespace InvariantsUniversality.Return.CountableSeparation.Milliken.HL

variable {ι : Type} {a b : ℕ → ℕ} {P : (ι → BinNode) → BinNode → Prop}

/-- Matrices on the actual sampled carrier, with unrelated representative heights. -/
def OnTree (s : ℕ → ℕ) (M : ι → Set BinNode) : Prop :=
  ∀ i, ∀ x ∈ M i, InTree s x

def BoxIn (M : ι → Set BinNode) (Q : Set (ι → BinNode)) : Prop :=
  ∀ z, InProduct M z → z ∈ Q

def SubBox (N M : ι → Set BinNode) : Prop := ∀ i, N i ⊆ M i

def RootBelow (s : ℕ → ℕ) (d : ℕ) (r : ι → BinNode) : Prop :=
  ∀ i, ∃ j < d, (r i).length = s j

def SomewhereBox (s : ℕ → ℕ) (Q : Set (ι → BinNode)) : Prop :=
  ∃ d r, RootBelow s d r ∧ ∃ N, OnTree s N ∧ CoversAbove s d r N ∧ BoxIn N Q

def DenseBox (s : ℕ → ℕ) (k : ℕ) (Q : Set (ι → BinNode)) : Prop :=
  ∃ N, OnTree s N ∧ Covers s k N ∧ BoxIn N Q

/-- Def. 3.4 tests vector hits, not submatrices. -/
def HighlyDense (s : ℕ → ℕ) (Q : Set (ι → BinNode)) : Prop :=
  ∀ k, ∃ m, ∀ M, OnTree s M → Covers s m M →
    ∀ r ∈ vectorLevel s k, ∃ z, InProduct M z ∧ Extends r z ∧ z ∈ Q

def HDHL (ι : Type) (s : ℕ → ℕ) : Prop :=
  ∀ Q : Set (ι → BinNode), HighlyDense s Q → ∀ k : ℕ, 0 < k → DenseBox s k Q

/-- The equivalent one-level form of Remark 3.8, with the whole schedule quantified. -/
def OneHD (ι : Type) : Prop :=
  ∀ s : ℕ → ℕ, StrictMono s → s 0 = 0 →
    ∀ Q : Set (ι → BinNode), ¬ SomewhereBox s Qᶜ → DenseBox s 1 Q

/-- A matrix at the actual sampled height, with one representative
over every selected word and no collisions after projecting back. -/
structure ProjectionBound (s : ℕ → ℕ) (l L : ℕ) (M : ι → Set BinNode) : Prop where
  bound : l ≤ L
  level : OnLevel s L M
  covers : Covers s l M
  unique : ∀ i, Set.InjOn (fun z : BinNode => z.take (s l)) (M i)

theorem OnLevel.onTree {s : ℕ → ℕ} {L : ℕ} {M : ι → Set BinNode}
    (h : OnLevel s L M) : OnTree s M := fun i x hx => ⟨L,h i x hx⟩

theorem OnTree.sub {s : ℕ → ℕ} {N M : ι → Set BinNode}
    (h : OnTree s M) (hN : SubBox N M) : OnTree s N :=
  fun i x hx => h i x (hN i hx)

#print axioms OnLevel.onTree
#print axioms OnTree.sub

end InvariantsUniversality.Return.CountableSeparation.Milliken.HL
