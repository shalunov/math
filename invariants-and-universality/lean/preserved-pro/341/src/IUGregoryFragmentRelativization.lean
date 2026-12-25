import IUGregoryCountableElementaryHulls

open Set Function
open scoped Classical
universe u

namespace InvariantsUniversality.GregoryFragment

def Formula.gAnd {n : ℕ} (p q : Formula n) : Formula n :=
  .conjunction (fun k => if k=0 then p else q)

theorem Formula.realize_gAnd {D : Type u} (R : RelationTape D) {n : ℕ}
    (p q : Formula n) (t : Fin n → D) :
    (p.gAnd q).realize R t ↔ p.realize R t ∧ q.realize R t := by
  change (∀ k : ℕ, (if k=0 then p else q).realize R t) ↔ _
  exact ⟨fun h => ⟨by simpa using h 0,by simpa using h 1⟩,
    fun ⟨hp,hq⟩ k => by split; exact hp; exact hq⟩

def Formula.gImp {n : ℕ} (p q : Formula n) : Formula n := (p.gAnd q.neg).neg

theorem Formula.realize_gImp {D : Type u} (R : RelationTape D) {n : ℕ}
    (p q : Formula n) (t : Fin n → D) :
    (p.gImp q).realize R t ↔ (p.realize R t → q.realize R t) := by
  unfold Formula.gImp
  simp only [Formula.realize,Formula.realize_gAnd]
  exact ⟨fun h hp => Classical.byContradiction (fun nq => h ⟨hp,nq⟩),
    fun h he => he.2 (h he.1)⟩

def Formula.gIff {n : ℕ} (p q : Formula n) : Formula n := (p.gImp q).gAnd (q.gImp p)

theorem Formula.realize_gIff {D : Type u} (R : RelationTape D) {n : ℕ}
    (p q : Formula n) (t : Fin n → D) :
    (p.gIff q).realize R t ↔ (p.realize R t ↔ q.realize R t) := by
  simp only [Formula.gIff,Formula.realize_gAnd,Formula.realize_gImp]
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩

/-- Reserve symbol zero at arity one, shifting every old relation label.
The new comparison is a genuine expansion by the old domain. -/
def RelationTape.marked {D : Type u} (R : RelationTape D) (S : Set D) : RelationTape D
  | k, 0, t => ∃ i : Fin k, k=1 ∧ t i ∈ S
  | k, l+1, t => R k l t

def Formula.mark {n : ℕ} (i : Fin n) : Formula n := .relation (k:=1) 0 (fun _ => i)

theorem Formula.realize_mark {D : Type u} (R : RelationTape D) (S : Set D)
    {n : ℕ} (i : Fin n) (t : Fin n → D) :
    (Formula.mark i).realize (R.marked S) t ↔ t i ∈ S := by
  change (∃ j : Fin 1, 1=1 ∧ t i ∈ S) ↔ t i ∈ S
  exact ⟨fun ⟨_,_,h⟩ => h,fun h => ⟨0,rfl,h⟩⟩

def Formula.rebase : {n : ℕ} → Formula n → Formula n
  | _, .equal i j => .equal i j
  | _, .relation l t => .relation (l+1) t
  | _, .neg p => p.rebase.neg
  | _, .conjunction ps => .conjunction (fun i => (ps i).rebase)
  | _, .existsOne p => p.rebase.existsOne

def Formula.markRelativize : {n : ℕ} → Formula n → Formula n
  | _, .equal i j => .equal i j
  | _, .relation l t => .relation (l+1) t
  | _, .neg p => p.markRelativize.neg
  | _, .conjunction ps => .conjunction (fun i => (ps i).markRelativize)
  | n, .existsOne p => ((Formula.mark (Fin.last n)).gAnd p.markRelativize).existsOne

theorem Formula.realize_rebase {D : Type u} (R : RelationTape D) (S : Set D)
    {n : ℕ} (p : Formula n) (t : Fin n → D) :
    p.rebase.realize (R.marked S) t ↔ p.realize R t := by
  induction p with
  | equal _ _ => rfl
  | relation _ _ => rfl
  | neg _ ih => exact not_congr (ih t)
  | conjunction _ ih => exact forall_congr' (fun j => ih j t)
  | existsOne _ ih => exact exists_congr (fun a => ih (Fin.snoc t a))

/-- Exact relativization of actual infinitary syntax including arbitrary
countable conjunctions and finite first-order quantifier strings. -/
theorem Formula.realize_markRelativize {D : Type u} (R : RelationTape D) (S : Set D)
    {n : ℕ} (p : Formula n) (t : Fin n → S) :
    p.markRelativize.realize (R.marked S) (Subtype.val ∘ t) ↔ p.realize (R.restrict S) t := by
  induction p with
  | equal _ _ => exact Subtype.ext_iff.symm
  | relation _ _ => rfl
  | neg _ ih => exact not_congr (ih t)
  | conjunction _ ih => exact forall_congr' (fun j => ih j t)
  | existsOne p ih =>
    have e (a : S) : Subtype.val ∘ Fin.snoc t a = Fin.snoc (Subtype.val ∘ t) a.val := by
      funext i
      refine Fin.lastCases ?_ (fun k => ?_) i <;> simp [Function.comp_apply]
    change (∃ a : D, ((Formula.mark _).gAnd p.markRelativize).realize (R.marked S)
      (Fin.snoc (Subtype.val ∘ t) a)) ↔ _
    simp only [Formula.realize_gAnd,Formula.realize_mark,Fin.snoc_last,Formula.realize]
    constructor
    · rintro ⟨a,ha,hh⟩
      exact ⟨⟨a,ha⟩,(ih (Fin.snoc t ⟨a,ha⟩)).mp ((e ⟨a,ha⟩).symm ▸ hh)⟩
    · rintro ⟨a,ha⟩
      exact ⟨a.val,a.property,e a ▸ (ih (Fin.snoc t a)).mpr ha⟩

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.Formula.realize_markRelativize
