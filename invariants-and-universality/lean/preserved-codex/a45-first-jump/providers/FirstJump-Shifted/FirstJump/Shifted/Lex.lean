import FirstJump.Minima.Compact
import FirstJump.Shifted.Game
import Mathlib.Order.PiLex

/-! Compact sections and their lexicographic minima. -/

open Set MeasureTheory Filter
open scoped Classical Topology ENNReal
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.Chapter8.MissingMass (join join_continuous)
open InvariantsUniversality.Chapter8.OrdinaryAD
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open RR RR.Enum RR.Transport
namespace FirstJump.Shifted
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

def Least (S : Set Tape) (m : Tape) := m ∈ S ∧ ∀ t ∈ S, toLex m ≤ toLex t

theorem Least.unique {S : Set Tape} {m n : Tape} (a : Least S m) (b : Least S n) :
    m = n := toLex.injective (le_antisymm (a.2 n b.1) (b.2 m a.1))

def firstLt (n : ℕ) (s t : Tape) := (∀ i < n, s i = t i) ∧ s n < t n

theorem clopen_firstLt {α : Type} [TopologicalSpace α] {s t : α → Tape}
    (hs : Continuous s) (ht : Continuous t) (n : ℕ) :
    IsClopen {x | firstLt n (s x) (t x)} := by
  have a (i) : Continuous (fun x => (s x i, t x i)) :=
    ((continuous_apply i).comp hs).prodMk ((continuous_apply i).comp ht)
  have b (i) (A : Set (Bool × Bool)) : IsClopen ((fun x => (s x i, t x i)) ⁻¹' A) :=
    ⟨(isClosed_discrete _).preimage (a i),(isOpen_discrete _).preimage (a i)⟩
  have e : {x | ∀ i < n, s x i = t x i} = ⋂ i ∈ Finset.range n, {x | s x i = t x i} := by
    ext x
    simp
  change IsClopen ({x | ∀ i < n, s x i = t x i} ∩ {x | s x n < t x n})
  rw [e]
  refine IsClopen.inter ⟨?_, ?_⟩ (b n {p | p.1 < p.2})
  · exact isClosed_iInter fun i => isClosed_iInter fun _ => (b i {p | p.1 = p.2}).1
  exact isOpen_biInter_finset fun i _ => (b i {p | p.1 = p.2}).2

theorem lex_iff (x y : Tape) : toLex x ≤ toLex y ↔ Minima.LexLE x y := by
  constructor
  · intro e n h
    exact le_of_not_gt fun t => (not_lt_of_ge e) ⟨n,fun i hi => (h i hi).symm,t⟩
  intro h
  apply le_of_not_gt
  rintro ⟨n,p,q⟩
  exact (not_lt_of_ge (h n fun i hi => (p i hi).symm)) q

theorem least_exists {S : Set Tape} (h : IsCompact S) (hne : S.Nonempty) :
    ∃ m, Least S m := by
  obtain ⟨m,r,l⟩ := Minima.least_of_closed h.isClosed hne
  exact ⟨m,r,fun t ht => (lex_iff m t).mpr (l t ht)⟩

theorem least_graph {α : Type} [TopologicalSpace α] [CompactSpace α] [T2Space α]
    [MeasurableSpace α] [BorelSpace α] [SecondCountableTopology α]
    {S : α → Set Tape} (h : IsClosed {z : α × Tape | z.2 ∈ S z.1}) :
    MeasurableSet {z : α × Tape | Least (S z.1) z.2} := by
  let A (n : ℕ) := {z : (α × Tape) × Tape |
    z.2 ∈ S z.1.1 ∧ firstLt n z.2 z.1.2}
  have a (n) : IsClosed (A n) :=
    (h.preimage (continuous_fst.fst.prodMk continuous_snd)).inter
      (clopen_firstLt continuous_snd continuous_fst.snd n).1
  have e : {z : α × Tape | Least (S z.1) z.2} =
      {z : α × Tape | z.2 ∈ S z.1} \ ⋃ n, Prod.fst '' A n := by
    ext z
    constructor
    · rintro ⟨w,u⟩
      refine ⟨w,?_⟩
      intro t
      obtain ⟨n,⟨v,y⟩,⟨p,q⟩,rfl⟩ := mem_iUnion.mp t
      exact (not_lt_of_ge (u y p)) ⟨n,q⟩
    rintro ⟨w,u⟩
    refine ⟨w,fun y hy => le_of_not_gt ?_⟩
    rintro ⟨n,q⟩
    exact u (mem_iUnion.mpr ⟨n,(z,y),⟨hy,q⟩,rfl⟩)
  rw [e]
  exact h.measurableSet.diff (MeasurableSet.iUnion fun n =>
    ((a n).isCompact.image continuous_fst).isClosed.measurableSet)

theorem least_measurable {α : Type} [TopologicalSpace α] [CompactSpace α] [T2Space α]
    [MeasurableSpace α] [BorelSpace α] [SecondCountableTopology α] [StandardBorelSpace α]
    {S : α → Set Tape} (h : IsClosed {z : α × Tape | z.2 ∈ S z.1})
    {f : α → Tape} (a : ∀ x, Least (S x) (f x)) : Measurable f := by
  intro U hu
  let G := {z : α × Tape | Least (S z.1) z.2} ∩ Prod.snd ⁻¹' U
  have e : f ⁻¹' U = Prod.fst '' G := by
    ext x
    constructor
    · exact fun t => ⟨(x,f x),⟨a x,t⟩,rfl⟩
    rintro ⟨⟨x,y⟩,⟨v,w⟩,rfl⟩
    change f x ∈ U
    rwa [(a x).unique v]
  rw [e]
  apply ((least_graph h).inter (hu.preimage measurable_snd)).image_of_measurable_injOn measurable_fst
  rintro ⟨x,y⟩ a ⟨z,t⟩ b u
  change x = z at u
  subst z
  exact Prod.ext rfl (Least.unique a.1 b.1)

end
end FirstJump.Shifted
