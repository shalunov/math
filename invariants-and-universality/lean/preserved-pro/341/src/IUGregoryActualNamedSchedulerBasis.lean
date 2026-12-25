import IUGregoryActualCanonicalDirectSetTruth
import IUGregoryNativeRawCollectionStock
import IUGregoryRawInternalUnionStock
import IUGregoryActualRawFiniteSyntaxObjects

universe basisD

namespace InvariantsUniversality.GregoryFragment

/-- Insertion is derived in the original raw structure, without a
power set, Replacement, or extent uniqueness. The first component
of (x,x) gives {x}; the double component of ({x},a) gives {{x},a}.
One actual internal union gives exactly a∪{x}. -/
theorem hasInternalInsert_of_actual_pair_union {D : Type basisD} (R : D→D→Prop)
    (pair : ∀ a b,∃ p,ModelsSetPair R p a b) (union : HasInternalUnion R) :
    HasInternalInsert R := by
  intro x a
  obtain ⟨_,s,_,hs,_,_⟩ := pair x x
  obtain ⟨_,_,t,_,ht,_⟩ := pair s a
  obtain ⟨b,hb⟩ := union t
  refine ⟨b,?_⟩
  intro z
  rw [hb z]
  constructor
  · rintro ⟨c,hc,hz⟩
    rcases (ht c).mp hc with rfl|rfl
    · exact Or.inl ((hs z).mp hz)
    · exact Or.inr hz
  · rintro (rfl|ha)
    · exact ⟨s,(ht s).mpr (Or.inl rfl),(hs _).mpr rfl⟩
    · exact ⟨a,(ht a).mpr (Or.inr rfl),ha⟩

/-- All and only the same ambient primitives used by named
Gregory scheduling. Each finite or unbounded-width typed program
still constructs and checks its own physical witnesses. This
does not stand for, or assume, a separate all-width oracle. -/
structure ActualNamedSchedulerRawBasis (E : ℕ→ℕ→Bool) (nums : ℕ→ℕ) where
  omega : ℕ
  atom : ℕ
  eqSym : ℕ
  neg : ℕ
  binder : ℕ
  all : ℕ
  unary : ℕ
  standard : OmegaStandard E nums omega
  tags : DirectSyntaxTags (rawMem E) atom unary all
  negUnary : rawMem E neg unary
  binderUnary : rawMem E binder unary
  negBinder : neg≠binder
  extensional : ∀ a b,(∀ z,rawMem E z a↔rawMem E z b)→a=b
  pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b
  coll : CollectsBoundedOverTuple (rawMem E)
  sep : SeparatesBoundedPredicates (rawMem E)
  union : HasInternalUnion (rawMem E)
  ins : HasInternalInsert (rawMem E)

structure ActualNamedSchedulerBasis (E : ℕ→ℕ→Bool) (nums : ℕ→ℕ) where
  basis : ActualNamedSchedulerRawBasis E nums

/-- Formation uses only the exact normalized Ω, fixed physical
tags, true pairs, Collection, Separation and union. The recorded
addresses are the caller's actual ones and no code object is
introduced as a new hypothesis. -/
theorem OmegaStandard.actual_named_scheduler_basis
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega unary eqSym : ℕ}
    (H : OmegaStandard E nums omega)
    (tags : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
    (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary) (hnb : nums 1≠nums 2)
    (ext : ∀ a b,(∀ z,rawMem E z a↔rawMem E z b)→a=b)
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b)
    (coll : CollectsBoundedOverTuple (rawMem E)) (sep : SeparatesBoundedPredicates (rawMem E))
    (union : HasInternalUnion (rawMem E)) :
    ∃ F : ActualNamedSchedulerBasis E nums,
      F.basis.omega=omega ∧ F.basis.atom=nums 0 ∧ F.basis.eqSym=eqSym ∧ F.basis.unary=unary ∧
      F.basis.neg=nums 1 ∧ F.basis.binder=nums 2 ∧ F.basis.all=nums 3 := by
  let F : ActualNamedSchedulerBasis E nums :=
    ⟨⟨omega,nums 0,eqSym,nums 1,nums 2,nums 3,unary,H,tags,hn,hb,hnb,
      ext,pair,coll,sep,union,hasInternalInsert_of_actual_pair_union (rawMem E) pair union⟩⟩
  exact ⟨F,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Example of the actual unbounded-width construction available
from these primitives: every genuine finite arity and slot map
is realized by its actual typed physical atom packet. -/
theorem ActualNamedSchedulerBasis.actual_argument_atom_tape
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} (F : ActualNamedSchedulerBasis E nums)
    {k n sym : ℕ} (args : Fin k→Fin n) :
    ∃ p,TypedRawAtomTape (E:=E) nums p F.basis.atom sym args :=
  F.basis.standard.actual_numeral_argument_atom_tape F.basis.pair F.basis.ins args

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.hasInternalInsert_of_actual_pair_union
#print axioms InvariantsUniversality.GregoryFragment.OmegaStandard.actual_named_scheduler_basis
