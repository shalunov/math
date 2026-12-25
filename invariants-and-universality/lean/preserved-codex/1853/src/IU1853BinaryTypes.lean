import IU1853AnalyticPair

open Set Function
open scoped Topology

namespace InvariantsUniversality.Return.CountableSeparation

abbrev BinNode := List Bool

def IsBinaryChain (i : Bool) (s : ℕ → BinNode) : Prop :=
  ∀ n, s n ++ [i] <+: s (n+1)

def IsZeroOneComb (t : ℕ → BinNode) : Prop :=
  ∃ s, IsBinaryChain false s ∧ ∀ n, s n ++ [true] <+: t n ∧
    (t n).length < (s (n+1)).length

def PreservesDirections (φ : BinNode → BinNode) : Prop :=
  ∀ (s t : BinNode) (i : Bool), s ++ [i] <+: t → φ s ++ [i] <+: φ t

def IsGapInjection {N : Type*} (I : PrintedIdeal N) (u : BinNode → N) : Prop :=
  Injective u ∧ ∀ i s, IsBinaryChain i s → u '' range s ∈ (gapSide I i).carrier

def NatTree (T : Set (List ℕ)) : Prop :=
  ∀ {s t : List ℕ}, s <+: t → t ∈ T → s ∈ T

def stem (x : BaireCode) (n : ℕ) : List ℕ := List.ofFn (fun j : Fin n => x j.val)

def WellFoundedTree (T : Set (List ℕ)) : Prop :=
  ¬ ∃ x : BaireCode, ∀ n, stem x n ∈ T

end InvariantsUniversality.Return.CountableSeparation
