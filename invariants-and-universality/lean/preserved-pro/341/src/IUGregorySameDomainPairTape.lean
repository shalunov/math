import Mathlib.Data.Fin.VecNotation
import IUGregoryAdmissibleIndexedCommitment
import Lean.Elab.Tactic.Omega

open Set Function
open scoped Classical
universe u

namespace InvariantsUniversality.GregoryFragment

/-- The actual base and new tapes share one underlying set. Index zero
is the graph of the elementary injection; the two relation banks are
disjoint. This is the interim countable-language code, not yet a finite
vocabulary extension. -/
def RelationTape.twoTape {D : Type u} (R S : RelationTape D) (e : D → D) : RelationTape D :=
  fun k l t =>
    if l=0 then ∃ i j : Fin k, i.val=0 ∧ j.val=1 ∧ e (t i)=t j
    else if l%2=1 then R k (l/2) t else S k (l/2-1) t

theorem RelationTape.twoTape_old {D : Type u} (R S : RelationTape D) (e : D → D)
    (k l : ℕ) (t : Fin k → D) :
    (R.twoTape S e) k (2*l+1) t ↔ R k l t := by
  have h₁ : (2*l+1)%2=1 := by omega
  have h₂ : (2*l+1)/2=l := by omega
  simp [RelationTape.twoTape,h₁,h₂]

theorem RelationTape.twoTape_new {D : Type u} (R S : RelationTape D) (e : D → D)
    (k l : ℕ) (t : Fin k → D) :
    (R.twoTape S e) k (2*l+2) t ↔ S k l t := by
  simp [RelationTape.twoTape]

theorem RelationTape.twoTape_edge {D : Type u} (R S : RelationTape D) (e : D → D)
    (t : Fin 2 → D) :
    (R.twoTape S e) 2 0 t ↔ e (t 0)=t 1 := by
  simp only [twoTape,ite_true]
  exact ⟨fun ⟨i,j,hi,hj,h⟩ =>
    (show i=(0 : Fin 2) from Fin.ext hi) ▸ ((show j=(1 : Fin 2) from Fin.ext hj) ▸ h),
    fun h => ⟨0,1,rfl,rfl,h⟩⟩

def Formula.changeTape (f : ℕ → ℕ) : {n : ℕ} → Formula n → Formula n
  | _, .equal i j => .equal i j
  | _, .relation l t => .relation (f l) t
  | _, .neg p => (p.changeTape f).neg
  | _, .conjunction ps => .conjunction (fun j => (ps j).changeTape f)
  | _, .existsOne p => (p.changeTape f).existsOne

theorem Formula.realize_changeTape {D : Type u} (R S : RelationTape D) (f : ℕ → ℕ)
    (he : ∀ k l t, S k (f l) t ↔ R k l t) {n : ℕ} (p : Formula n) (t : Fin n → D) :
    (p.changeTape f).realize S t ↔ p.realize R t := by
  induction p with
  | equal a b => rfl
  | relation l q => exact he _ l (t ∘ q)
  | neg p ih => exact not_congr (ih t)
  | conjunction ps ih => exact forall_congr' (fun j => ih j t)
  | existsOne p ih => exact exists_congr (fun a => ih (Fin.snoc t a))

def Formula.graphPairs (n : ℕ) : Formula (n+n) :=
  .conjunction (fun j => if h : j<n then
    .relation (k:=2) 0 ![Fin.castAdd n ⟨j,h⟩, Fin.natAdd n ⟨j,h⟩] else .truthF)

theorem Formula.realize_graphPairs {D : Type u} (R S : RelationTape D) (e : D → D)
    (n : ℕ) (t : Fin (n+n) → D) :
    (Formula.graphPairs n).realize (R.twoTape S e) t ↔
      ∀ j : Fin n, e (t (Fin.castAdd n j))=t (Fin.natAdd n j) := by
  change (∀ j : ℕ, (if h : j<n then
    (Formula.relation (k:=2) 0 ![Fin.castAdd n ⟨j,h⟩,Fin.natAdd n ⟨j,h⟩])
    else Formula.truthF).realize (R.twoTape S e) t) ↔ _
  have hh (j : Fin n) :
      (Formula.relation (k:=2) 0 ![Fin.castAdd n j,Fin.natAdd n j]).realize (R.twoTape S e) t ↔
      e (t (Fin.castAdd n j))=t (Fin.natAdd n j) := by
    exact RelationTape.twoTape_edge R S e _
  constructor
  · intro h j
    have q := h j.val
    rw [dite_eq_left j.isLt] at q
    exact (hh j).mp q
  · intro h j
    split
    · rename_i hj
      exact (hh ⟨j,hj⟩).mpr (h ⟨j,hj⟩)
    · exact Formula.realize_truthF _ t

/-- Each actual formula gives one same-domain axiom of agreement under
the elementary injection. This uses one real finite tuple of each tape. -/
def Formula.sameDomainElementarity {n : ℕ} (p : Formula n) : Formula 0 :=
  ((Formula.graphPairs n).gImp
    (((p.changeTape (fun l => 2*l+1)).renameSlots (Fin.castAdd n)).gIff
     ((p.changeTape (fun l => 2*l+2)).renameSlots (Fin.natAdd n)))).universalClosure

theorem Formula.realize_sameDomainElementarity {D : Type u} (R S : RelationTape D)
    (e : D → D) {n : ℕ} (p : Formula n) :
    p.sameDomainElementarity.realize (R.twoTape S e) Fin.elim0 ↔
      ∀ t, p.realize R t ↔ p.realize S (e ∘ t) := by
  rw [Formula.sameDomainElementarity,Formula.realize_universalClosure]
  simp only [Formula.realize_gImp, Formula.realize_gIff, Formula.realize_graphPairs,
    Formula.realize_renameSlots, Formula.realize_changeTape R _ _ (RelationTape.twoTape_old R S e),
    Formula.realize_changeTape S _ _ (RelationTape.twoTape_new R S e)]
  constructor
  · intro h t
    let v := Fin.append t (e ∘ t)
    have h1 : v ∘ Fin.castAdd n = t := by
      funext i
      simp [v,Function.comp_apply]
    have h2 : v ∘ Fin.natAdd n = e ∘ t := by
      funext i
      exact Fin.append_right t (e ∘ t) i
    have h3 (i : Fin n) : e (v (Fin.castAdd n i)) = v (Fin.natAdd n i) := by
      exact (congrArg e (congrFun h1 i)).trans (congrFun h2 i).symm
    exact h2 ▸ h1 ▸ h v h3
  · intro h t ht
    have he : e ∘ (t ∘ Fin.castAdd n) = t ∘ Fin.natAdd n := funext ht
    exact he ▸ h (t ∘ Fin.castAdd n)

def sameDomainProperAxiom : Formula 0 :=
  ((Formula.relation (k:=2) 0 ![(1 : Fin 2),(0 : Fin 2)]).neg.allOne).existsOne

theorem realize_sameDomainProperAxiom {D : Type u} (R S : RelationTape D) (e : D → D) :
    sameDomainProperAxiom.realize (R.twoTape S e) Fin.elim0 ↔ ¬ Surjective e := by
  change (∃ b : D, ((Formula.relation (k:=2) 0 ![(1 : Fin 2),(0 : Fin 2)]).neg.allOne).realize
    (R.twoTape S e) (Fin.snoc Fin.elim0 b)) ↔ _
  calc
    _ ↔ ∃ b, ∀ a, e a ≠ b := by
      apply exists_congr
      intro b
      rw [Formula.realize_allOne]
      apply forall_congr'
      intro a
      change (¬ (R.twoTape S e) 2 0 ((Fin.snoc (Fin.snoc Fin.elim0 b) a) ∘
        ![(1 : Fin 2),(0 : Fin 2)])) ↔ _
      rw [RelationTape.twoTape_edge]
      exact Iff.rfl
    _ ↔ _ := by
      unfold Surjective
      push Not
      rfl

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.Formula.realize_sameDomainElementarity
#print axioms InvariantsUniversality.GregoryFragment.realize_sameDomainProperAxiom
