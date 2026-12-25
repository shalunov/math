import IUGregoryNativeRawInternalUnionStock
import IUGregoryActualCanonicalOmegaStandard
import IUGregoryActualCanonicalSharedTypedRawShape

open Set Function
universe u
namespace InvariantsUniversality.GregoryFragment

/-- A real finite set in the ambient model containing exactly the
specified external finite roster of its elements. Only actual
empty and insertion are used, not general enumeration closure. -/
theorem actual_finite_member_set {D : Type u} (R : D→D→Prop)
    (empty : D) (hEmpty : ∀ x,¬R x empty) (insert : HasInternalInsert R)
    {n : ℕ} (roster : Fin n→D) : ∃ g,∀ x,R x g ↔ ∃ j,x=roster j := by
  induction n with
  | zero =>
    refine ⟨empty,fun x=>⟨fun hx=>(hEmpty x hx).elim,?_⟩⟩
    rintro ⟨j,_⟩
    exact Fin.elim0 j
  | succ n ih =>
    obtain ⟨old,hOld⟩ := ih (roster∘Fin.castSucc)
    obtain ⟨g,hg⟩ := insert (roster (Fin.last n)) old
    refine ⟨g,fun x=>(hg x).trans ?_⟩
    constructor
    · rintro (e|e)
      · exact ⟨Fin.last n,e⟩
      · obtain ⟨j,hj⟩ := (hOld x).mp e
        exact ⟨j.castSucc,hj⟩
    · rintro ⟨j,e⟩
      revert e
      refine Fin.lastCases (fun eq=>Or.inl eq) (fun i eq=>?_ ) j
      exact Or.inr ((hOld x).mpr ⟨i,eq⟩)

theorem actual_finite_index_graph {D : Type u} (R : D→D→Prop)
    (empty : D) (hEmpty : ∀ x,¬R x empty) (insert : HasInternalInsert R)
    (pair : ∀ a b,∃ p,ModelsSetPair R p a b)
    {n : ℕ} (idx val : Fin n→D) : ∃ g,ModelsIndexGraph R idx val g := by
  classical
  let rows (i : Fin n) := Classical.choose (pair (idx i) (val i))
  have row (i : Fin n) : ModelsSetPair R (rows i) (idx i) (val i) :=
    Classical.choose_spec (pair (idx i) (val i))
  obtain ⟨g,hg⟩ := actual_finite_member_set R empty hEmpty insert rows
  refine ⟨g,fun i=>⟨rows i,(hg _).mpr ⟨i,rfl⟩,row i⟩,?_⟩
  intro p hp
  obtain ⟨i,rfl⟩ := (hg p).mp hp
  exact ⟨i,row i⟩

theorem OmegaStandard.actual_numeral_argument_atom_tape
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega atom sym k n : ℕ}
    (H : OmegaStandard E nums omega)
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b)
    (insert : HasInternalInsert (rawMem E)) (args : Fin k→Fin n) :
    ∃ p,TypedRawAtomTape (E:=E) nums p atom sym args := by
  let R := rawMem E
  have empty : ∀ x,¬R x (nums 0) := by
    intro x h
    exact Bool.false_ne_true ((H.1 x).symm.trans h)
  obtain ⟨g,hg⟩ := actual_finite_index_graph R (nums 0) empty insert pair
    (fun i : Fin k=>nums i) (fun i=>nums (args i))
  obtain ⟨r,hr⟩ := pair (nums k) g
  obtain ⟨q,hq⟩ := pair sym r
  obtain ⟨p,hp⟩ := pair atom q
  exact ⟨p,g,⟨q,r,hp,hq,hr⟩,hg⟩

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.actual_finite_member_set
#print axioms InvariantsUniversality.GregoryFragment.OmegaStandard.actual_numeral_argument_atom_tape
