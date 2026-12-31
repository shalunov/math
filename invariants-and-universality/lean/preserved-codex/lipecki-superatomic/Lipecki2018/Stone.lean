import Mathlib.MeasureTheory.SetAlgebra
import Mathlib.Data.Set.Countable

/-! The Stone points and the ideal formulation of superatomicity on a set algebra. -/
open Set MeasureTheory
namespace Lipecki2018
variable {Ω : Type*} {N I : Set (Set Ω)} {C D : Set Ω}

/-- An ideal of the Boolean algebra N of sets. -/
structure IdealOn (N I : Set (Set Ω)) : Prop where
  sub : I ⊆ N
  empty : ∅ ∈ I
  down : ∀ {A B}, A ∈ N → B ∈ I → A ⊆ B → A ∈ I
  union : ∀ {A B}, A ∈ I → B ∈ I → A ∪ B ∈ I

/-- The class of C is nonzero in N/I and admits no split into two nonzero classes. -/
structure QuotientAtom (N I : Set (Set Ω)) (C : Set Ω) : Prop where
  mem : C ∈ N
  nz : C ∉ I
  indivisible : ∀ D ∈ N, C ∩ D ∈ I ∨ C \ D ∈ I

/-- Every nonzero quotient of N has an atom, written in representatives. -/
def Superatomic (N : Set (Set Ω)) : Prop :=
  ∀ I, IdealOn N I → univ ∉ I → ∃ C, QuotientAtom N I C

/-- Ultrafilters on the given algebra, with all their axioms on actual events. -/
structure StonePoint (N : Set (Set Ω)) where
  sets : Set (Set Ω)
  sub : sets ⊆ N
  full : univ ∈ sets
  proper : ∅ ∉ sets
  up : ∀ {A B}, A ∈ sets → B ∈ N → A ⊆ B → B ∈ sets
  inter : ∀ {A B}, A ∈ sets → B ∈ sets → A ∩ B ∈ sets
  decide : ∀ D ∈ N, D ∈ sets ∨ Dᶜ ∈ sets

theorem StonePoint.ext {u v : StonePoint N} (h : u.sets = v.sets) : u = v := by
  cases u
  cases v
  cases h
  rfl

theorem StonePoint.or_mem (u : StonePoint N) (hA : C ∈ N) (hB : D ∈ N)
    (h : C ∪ D ∈ u.sets) : C ∈ u.sets ∨ D ∈ u.sets := by
  rcases u.decide C hA with a | a
  · exact .inl a
  · exact .inr (u.up (u.inter h a) hB fun _ hx => hx.1.resolve_left hx.2)

def QuotientAtom.point (c : QuotientAtom N I C) (n : IsSetAlgebra N) (i : IdealOn N I) :
    StonePoint N where
  sets := {D | D ∈ N ∧ C \ D ∈ I}
  sub := fun _ h => h.1
  full := ⟨n.univ_mem, by simpa using i.empty⟩
  proper := fun h => c.nz (by simpa using h.2)
  up := fun {_ B} ha hb ab => ⟨hb, i.down (n.sdiff_mem c.mem hb) ha.2
    (fun _ hx => ⟨hx.1, fun ht => hx.2 (ab ht)⟩)⟩
  inter := by
    intro A B a b
    refine ⟨n.inter_mem a.1 b.1, i.down (n.sdiff_mem c.mem (n.inter_mem a.1 b.1))
      (i.union a.2 b.2) ?_⟩
    intro x hx
    by_cases h : x ∈ A
    · exact .inr ⟨hx.1,fun hb => hx.2 ⟨h,hb⟩⟩
    · exact .inl ⟨hx.1,h⟩
  decide := by
    intro D d
    rcases c.indivisible D d with h | h
    · exact .inr ⟨n.compl_mem d, by simpa [sdiff_eq] using h⟩
    · exact .inl ⟨d,h⟩

def hit (N : Set (Set Ω)) (A : Set Ω) : Set (StonePoint N) := {u | A ∈ u.sets}

/-- Countability of the Stone space. Remove all countable basic open sets.
A quotient atom for the remaining points can contain at most one of them. -/
theorem countable_points (n : IsSetAlgebra N) (hc : N.Countable) (s : Superatomic N) :
    Countable (StonePoint N) := by
  let I : Set (Set Ω) := {D | D ∈ N ∧ (hit N D).Countable}
  have i : IdealOn N I := by
    refine ⟨fun _ h => h.1, ⟨n.empty_mem, countable_empty.mono fun u hu => (u.proper hu).elim⟩,
      fun {_ _} a b h => ⟨a, b.2.mono fun u hu => u.up hu b.1 h⟩, ?_⟩
    exact fun {_ _} a b => ⟨n.union_mem a.1 b.1,
      (a.2.union b.2).mono fun u hu => u.or_mem a.1 b.1 hu⟩
  by_cases h : univ ∈ I
  · exact countable_univ_iff.mp (h.2.mono fun u _ => u.full)
  obtain ⟨C,c⟩ := s I i h
  let : Countable I := (hc.mono i.sub).to_subtype
  let E := ⋃ D : I, hit N D.val
  have ec : E.Countable := countable_iUnion fun D => D.property.2
  have rem : (hit N C \ E).Subsingleton := by
    have unique : ∀ u ∈ hit N C \ E, u = c.point n i := by
      intro u hu
      apply StonePoint.ext
      ext D
      change D ∈ u.sets ↔ D ∈ N ∧ C \ D ∈ I
      have cut : ∀ {B}, B ∈ u.sets → B ∉ I :=
        fun {B} hb bi => hu.2 (mem_iUnion.mpr ⟨⟨B,bi⟩,hb⟩)
      constructor
      · intro d
        exact ⟨u.sub d, (c.indivisible D (u.sub d)).resolve_left (cut (u.inter hu.1 d))⟩
      · rintro ⟨d,e⟩
        exact (u.decide D d).resolve_right fun hd => cut (u.inter hu.1 hd) e
    exact fun u hu v hv => (unique u hu).trans (unique v hv).symm
  apply False.elim
  apply c.nz
  refine ⟨c.mem, (ec.union rem.countable).mono ?_⟩
  intro u hu
  exact or_iff_not_imp_left.mpr fun h => ⟨hu,h⟩

end Lipecki2018
