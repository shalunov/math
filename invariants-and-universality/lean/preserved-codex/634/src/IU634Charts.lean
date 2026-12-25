import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Pi

/-! # Chapter 6, Lemma 6.3.4 — words on selected rows
A slot consists of a row and one of the two input labels. A chart can
select infinitely many slots. A finite square restricts only finitely many.
-/

namespace InvariantsUniversality.Chapter6.Thinning

abbrev C := ℕ → Bool
abbrev Grid := ℕ → C

def Box {S : Set (ℕ × Bool)} (m : ℕ) (x y : ↥S → C) : Prop :=
  ∀ s, s.val.1 < m → ∀ i < m, y s i = x s i

/-- One test on a fixed pair of finite input assignments at a fixed stage.
The bank may share words between demands. Within a demand its addresses
must be distinct. -/
structure Demand (K : Type) where
  use : Set (ℕ × Bool)
  U : Set (↥use → C)
  ho : IsOpen U
  hd : Dense U
  addr : ↥use → ℕ × K
  row : ∀ s, (addr s).1 = s.val.1
  inj : Function.Injective addr
  old : ↥use → C

def Demand.read {K : Type} (d : Demand K) (cut : ℕ) (bank : (ℕ × K) → C)
    (s : ↥d.use) (i : ℕ) : Bool :=
  if s.val.1 < cut ∧ i < cut then d.old s i else bank (d.addr s) i

end InvariantsUniversality.Chapter6.Thinning
