import IU231Criterion
import IU233Choice

/-! Borel observations and prescribed quotient images on the original bank.
The competitor index and each product index may be empty, finite, or infinite. -/
open Set Function Filter MeasureTheory
open InvariantsUniversality.PrimeExtension
open scoped Classical
namespace InvariantsUniversality.Resampling.Collision

universe u v

/-- A reduction to the ambient equivalence, with a Borel reduction on the
same domain to a countable product of equivalences of the specified rank. -/
structure Competitor {Y : Type v} [MeasurableSpace Y] (R : Y → Y → Prop)
    (Γ : RankClass) (α : Ordinal.{0}) where
  D : Type v
  [measD : MeasurableSpace D]
  [stdD : StandardBorelSpace D]
  F : D → D → Prop
  equivF : Equivalence F
  g : D → Y
  mg : Measurable g
  reduces : ∀ a b, F a b ↔ R (g a) (g b)
  N : Type
  [cntN : Countable N]
  Z : N → Type v
  [topZ : ∀ i, TopologicalSpace (Z i)]
  [polZ : ∀ i, PolishSpace (Z i)]
  [measZ : ∀ i, MeasurableSpace (Z i)]
  [borZ : ∀ i, BorelSpace (Z i)]
  G : ∀ i, Z i → Z i → Prop
  equivG : ∀ i, Equivalence (G i)
  rankG : ∀ i, HasRank Γ α {p : Z i × Z i | G i p.1 p.2}
  read : D → ∀ i, Z i
  mread : Measurable read
  product : ∀ a b, F a b ↔ ∀ i, G i (read a i) (read b i)

attribute [instance] Competitor.measD Competitor.stdD Competitor.cntN
  Competitor.topZ Competitor.polZ Competitor.measZ Competitor.borZ

structure Trial (X : ℕ → Type u) [∀ i, MeasurableSpace (X i)]
    (I : BitIdeal ℕ) (Γ : RankClass) (α : Ordinal.{0}) where
  Y : Type v
  [measY : MeasurableSpace Y]
  [stdY : StandardBorelSpace Y]
  R : Y → Y → Prop
  equivR : Equivalence R
  borelR : MeasurableSet {p : Y × Y | R p.1 p.2}
  f : Bank X → Y
  mf : Measurable f
  obs : Observes I f R
  J : Type
  [cntJ : Countable J]
  c : J → Competitor R Γ α

attribute [instance] Trial.measY Trial.stdY Trial.cntJ

variable {X : ℕ → Type u} [∀ i, MeasurableSpace (X i)]
  {I : BitIdeal ℕ} {Γ : RankClass} {α : Ordinal.{0}}

namespace Trial
variable (d : Trial.{u,v} X I Γ α)

def incidence (j : d.J) : Set (Bank X × (d.c j).D) :=
  {p | d.R (d.f p.1) ((d.c j).g p.2)}

def hit (j : d.J) : Set (Bank X) := Prod.fst '' d.incidence j

theorem hit_iff (j : d.J) (x : Bank X) :
    x ∈ d.hit j ↔ ∃ y, d.R (d.f x) ((d.c j).g y) := by
  constructor
  · rintro ⟨⟨z,y⟩,hy,rfl⟩
    exact ⟨y,hy⟩
  · rintro ⟨y,hy⟩
    exact ⟨(x,y),hy,rfl⟩

def Avoids (x : Bank X) : Prop := ∀ j y, ¬ d.R (d.f x) ((d.c j).g y)

def Reduces : Prop := ∀ x y, d.R (d.f x) (d.f y) → E I x y

def OnSet (L : Filter (Bank X)) (S : Set (Bank X)) : Prop :=
  ((∃ y, ∀ x ∈ S, d.R y (d.f x)) ∨ (∀ x ∈ S, d.Avoids x)) ∧
  (d.Reduces → ¬ OneClass L d.f d.R ∧ ∀ x ∈ S, d.Avoids x)

end Trial

def Inclusive (X : ℕ → Type u) [∀ i, MeasurableSpace (X i)]
    (I : BitIdeal ℕ) (Γ : RankClass) (α : Ordinal.{0}) (L : Filter (Bank X)) : Prop :=
  ∀ d : Trial.{u,v} X I Γ α, OneClass L d.f d.R ∨ ∀ᶠ x in L, d.Avoids x

def Simultaneous (X : ℕ → Type u) [∀ i, MeasurableSpace (X i)]
    (I : BitIdeal ℕ) (Γ : RankClass) (α : Ordinal.{0}) (L : Filter (Bank X)) : Prop :=
  ∀ (ι : Type) [Countable ι] (d : ι → Trial.{u,v} X I Γ α),
    ∃ S ∈ L, ∀ i, (d i).OnSet L S

theorem simultaneous_of_inclusive {L : Filter (Bank X)} [CountableInterFilter L]
    (inc : Inclusive.{u,v} X I Γ α L)
    (excl : ∀ d : Trial.{u,v} X I Γ α, d.Reduces → ¬ OneClass L d.f d.R) :
    Simultaneous.{u,v} X I Γ α L := by
  intro ι _ d
  have h (i : ι) : ∃ S ∈ L, (d i).OnSet L S := by
    rcases inc (d i) with ⟨y,hy⟩ | ha
    · exact ⟨_,hy,Or.inl ⟨y,fun _ hx => hx⟩,fun red => (excl (d i) red ⟨y,hy⟩).elim⟩
    · exact ⟨_,ha,Or.inr (fun _ hx => hx),fun red => ⟨excl (d i) red,fun _ hx => hx⟩⟩
  choose S hS good using h
  refine ⟨⋂ i, S i, countable_iInter_mem.mpr hS, fun i => ?_⟩
  have sub := iInter_subset S i
  refine ⟨?_,fun red => ⟨((good i).2 red).1,fun x hx => ((good i).2 red).2 x (sub hx)⟩⟩
  rcases (good i).1 with ⟨y,hy⟩ | ha
  · exact Or.inl ⟨y,fun x hx => hy x (sub hx)⟩
  · exact Or.inr fun x hx => ha x (sub hx)

theorem inclusive_of_simultaneous {L : Filter (Bank X)}
    (h : Simultaneous.{u,v} X I Γ α L) : Inclusive.{u,v} X I Γ α L := by
  intro d
  obtain ⟨S,hs,good⟩ := h Unit (fun _ => d)
  rcases (good ()).1 with ⟨y,hy⟩ | ha
  · exact Or.inl ⟨y,mem_of_superset hs hy⟩
  · exact Or.inr (mem_of_superset hs ha)

end InvariantsUniversality.Resampling.Collision
