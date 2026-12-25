import IUGregoryActualDeltaBindPairStock
import IUGregoryActualRawFiniteSyntaxObjects

open Set Function
open scoped Classical
universe u
namespace InvariantsUniversality.GregoryFragment

abbrev RawFiniteMembers {D : Type u} (R : D→D→Prop) (a : D) :=
  {x : D // R x a}

def RawOrientedGraphRead {D : Type u} (R : D→D→Prop) (flip : Bool) (g x y : D) : Prop :=
  if flip then RawRunValue R g y x else RawRunValue R g x y

def RawUniqueGraphNeighbors {D : Type u} (R : D→D→Prop) (flip : Bool) (a b g : D) : Prop :=
  ∀ x, R x a → ∃ y, R y b ∧ RawOrientedGraphRead R flip g x y ∧
    ∀ z, R z b → RawOrientedGraphRead R flip g x z → z=y

/-- Exact external meaning of a bounded check on one actual
graph, including no junk rows, and uniqueness in both directions. -/
structure RawBijectionOnMembers {D : Type u} (R : D→D→Prop) (a b g : D) : Prop where
  rows : ∀ p, R p g → ∃ x y, ModelsSetPair R p x y ∧ R x a ∧ R y b
  direct : RawUniqueGraphNeighbors R false a b g
  reverse : RawUniqueGraphNeighbors R true b a g

namespace DeltaFormula

def rawOrientedGraphReadF {n : ℕ} (flip : Bool) (g x y : Fin n) : DeltaFormula n :=
  if flip then rawRunValue g y x else rawRunValue g x y

theorem realize_rawOrientedGraphReadF {D : Type u} (R : D→D→Prop)
    {n : ℕ} (flip : Bool) (g x y : Fin n) (t : Fin n→D) :
    (rawOrientedGraphReadF flip g x y).realize R t ↔
      RawOrientedGraphRead R flip (t g) (t x) (t y) := by
  cases flip <;> simp [rawOrientedGraphReadF,RawOrientedGraphRead,realize_rawRunValue]

def rawUniqueGraphNeighborsF {n : ℕ} (flip : Bool) (a b g : Fin n) : DeltaFormula n :=
  bAll a (fun i x => bExists (i b) (fun j y =>
    (rawOrientedGraphReadF flip (j (i g)) (j x) y).and
      (bAll (j (i b)) (fun k z =>
        (rawOrientedGraphReadF flip (k (j (i g))) (k (j x)) z).bImp (DeltaFormula.equal z (k y))))))

theorem realize_rawUniqueGraphNeighborsF {D : Type u} (R : D→D→Prop)
    {n : ℕ} (flip : Bool) (a b g : Fin n) (t : Fin n→D) :
    (rawUniqueGraphNeighborsF flip a b g).realize R t ↔
      RawUniqueGraphNeighbors R flip (t a) (t b) (t g) := by
  simp only [rawUniqueGraphNeighborsF,RawUniqueGraphNeighbors,realize_bAll,realize_bExists,
    DeltaFormula.realize,realize_bImp,realize_rawOrientedGraphReadF,Fin.snoc_castSucc,Fin.snoc_last]

def rawBijectionRowsF {n : ℕ} (a b g : Fin n) : DeltaFormula n :=
  bAll g (fun u p => bindActualPair p (fun v x y =>
    (DeltaFormula.mem x (v (u a))).and (DeltaFormula.mem y (v (u b)))))

theorem realize_rawBijectionRowsF {D : Type u} (R : D→D→Prop)
    {n : ℕ} (a b g : Fin n) (t : Fin n→D) :
    (rawBijectionRowsF a b g).realize R t ↔
      ∀ p, R p (t g) → ∃ x y, ModelsSetPair R p x y ∧ R x (t a) ∧ R y (t b) := by
  rw [rawBijectionRowsF,realize_bAll]
  apply forall_congr'
  intro p
  apply imp_congr_right
  intro _
  simpa only [Fin.snoc_last,Fin.snoc_castSucc] using
    realize_bindActualPair_of_exactRead R (Fin.last n)
      (fun u x y => (DeltaFormula.mem x (u a.castSucc)).and (DeltaFormula.mem y (u b.castSucc)))
      (Fin.snoc t p) (fun x y => R x (t a) ∧ R y (t b))
      (fun s x r y => by simp only [DeltaFormula.realize,Fin.snoc_last,Fin.snoc_castSucc])

def rawBijectionOnMembersF {n : ℕ} (a b g : Fin n) : DeltaFormula n :=
  (rawBijectionRowsF a b g).and
    ((rawUniqueGraphNeighborsF false a b g).and (rawUniqueGraphNeighborsF true b a g))

theorem realize_rawBijectionOnMembersF {D : Type u} (R : D→D→Prop)
    {n : ℕ} (a b g : Fin n) (t : Fin n→D) :
    (rawBijectionOnMembersF a b g).realize R t ↔ RawBijectionOnMembers R (t a) (t b) (t g) := by
  simp only [rawBijectionOnMembersF,DeltaFormula.realize,realize_rawBijectionRowsF,
    realize_rawUniqueGraphNeighborsF]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.rows,h.direct,h.reverse⟩⟩

end DeltaFormula

namespace RawBijectionOnMembers

variable {D : Type u} {R : D→D→Prop} {a b g : D}

noncomputable def equiv (h : RawBijectionOnMembers R a b g) :
    RawFiniteMembers R a ≃ RawFiniteMembers R b := by
  classical
  let f (x : RawFiniteMembers R a) : RawFiniteMembers R b :=
    ⟨(h.direct x.val x.property).choose,(h.direct x.val x.property).choose_spec.1⟩
  have edge (x : RawFiniteMembers R a) : RawRunValue R g x.val (f x).val :=
    (h.direct x.val x.property).choose_spec.2.1
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro x x' e
    obtain ⟨z,_,_,unique⟩ := h.reverse (f x).val (f x).property
    have hx := unique x.val x.property (edge x)
    have hx' := unique x'.val x'.property (by rw [e]; exact edge x')
    exact Subtype.ext (hx.trans hx'.symm)
  · intro y
    obtain ⟨x,hx,xy,_⟩ := h.reverse y.val y.property
    refine ⟨⟨x,hx⟩,Subtype.ext ?_⟩
    exact (((h.direct x hx).choose_spec.2.2 _ y.property xy).symm)

theorem exists_of_actual_finite_equiv
    (empty : D) (hEmpty : ∀ x, ¬R x empty) (ins : HasInternalInsert R)
    (pair : ∀ x y, ∃ p, ModelsSetPair R p x y)
    {n : ℕ} (L : Fin n ≃ RawFiniteMembers R a)
    (e : RawFiniteMembers R a ≃ RawFiniteMembers R b) :
    ∃ g, RawBijectionOnMembers R a b g := by
  let U := L.trans e
  obtain ⟨g,hg⟩ := actual_finite_index_graph R empty hEmpty ins pair
    (fun i => (L i).val) (fun i => (U i).val)
  have read (x y : D) : RawRunValue R g x y ↔
      ∃ i, x=(L i).val ∧ y=(U i).val := by
    constructor
    · rintro ⟨p,hp,h⟩
      obtain ⟨i,hi⟩ := hg.2 p hp
      exact ⟨i,h.components_unique hi⟩
    · rintro ⟨i,rfl,rfl⟩
      exact hg.1 i
  refine ⟨g,?_ ,?_ ,?_⟩
  · intro p hp
    obtain ⟨i,hi⟩ := hg.2 p hp
    exact ⟨(L i).val,(U i).val,hi,(L i).property,(U i).property⟩
  · intro x hx
    let i := L.symm ⟨x,hx⟩
    have hi : x=(L i).val := (congrArg Subtype.val (L.apply_symm_apply ⟨x,hx⟩)).symm
    refine ⟨(U i).val,(U i).property,(read _ _).mpr ⟨i,hi,rfl⟩,?_⟩
    intro y _ h
    obtain ⟨j,hj,rfl⟩ := (read _ _).mp h
    have ij : i=j := L.injective (Subtype.ext (hi.symm.trans hj))
    exact congrArg (fun k => (U k).val) ij.symm
  · intro y hy
    let i := U.symm ⟨y,hy⟩
    have hi : y=(U i).val := (congrArg Subtype.val (U.apply_symm_apply ⟨y,hy⟩)).symm
    refine ⟨(L i).val,(L i).property,(read _ _).mpr ⟨i,rfl,hi⟩,?_⟩
    intro x _ h
    obtain ⟨j,rfl,hj⟩ := (read _ _).mp h
    have ij : i=j := U.injective (Subtype.ext (hi.symm.trans hj))
    exact congrArg (fun k => (L k).val) ij.symm

end RawBijectionOnMembers
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.realize_rawBijectionOnMembersF
#print axioms InvariantsUniversality.GregoryFragment.RawBijectionOnMembers.exists_of_actual_finite_equiv
