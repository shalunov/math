import IUGregoryFiniteVocabularyFormulaReader

open Set Function
open scoped Classical
universe u

namespace InvariantsUniversality.GregoryFragment

def RelationTape.addEdge {D : Type u} (R : RelationTape D) (E : D → D → Prop) :
    RelationTape D
  | 2, 0, t => E (t 0) (t 1)
  | k, l+1, t => R k l t
  | _, 0, _ => False

theorem FiniteTapeCodec.expand_addEdge {D : Type u} (C : FiniteTapeCodec D)
    (R : RelationTape D) (E : D → D → Prop) (t : Fin 2 → D) :
    (C.expand (R.addEdge E)) 2 4 t ↔ E (t 0) (t 1) := by
  exact (C.expand_old (R.addEdge E) 2 0 t).trans Iff.rfl

theorem FiniteTapeCodec.expand_addEdge_old {D : Type u} (C : FiniteTapeCodec D)
    (R : RelationTape D) (E : D → D → Prop) (k l : ℕ) (t : Fin k → D) :
    (C.expand (R.addEdge E)) k (l+5) t ↔ R k l t := by
  refine (C.expand_old (R.addEdge E) k (l+1) t).trans ?_
  cases k with
  | zero => rfl
  | succ k =>
    cases k with
    | zero => rfl
    | succ k => cases k <;> rfl

def Formula.finiteEdge {n : ℕ} (a b : Fin n) : Formula n :=
  .relation (k:=2) 4 ![a,b]

theorem Formula.realize_finiteEdge {D : Type u} (C : FiniteTapeCodec D)
    (R : RelationTape D) (E : D → D → Prop) {n : ℕ} (a b : Fin n) (t : Fin n → D) :
    (Formula.finiteEdge a b).realize (C.expand (R.addEdge E)) t ↔ E (t a) (t b) :=
  C.expand_addEdge R E _

def Formula.finiteGraphPairs (n : ℕ) : Formula (n+n) :=
  .conjunction (fun j => if h : j<n then
    .finiteEdge (Fin.castAdd n ⟨j,h⟩) (Fin.natAdd n ⟨j,h⟩) else .truthF)

theorem Formula.realize_finiteGraphPairs {D : Type u} (C : FiniteTapeCodec D)
    (R : RelationTape D) (E : D → D → Prop) (n : ℕ) (t : Fin (n+n) → D) :
    (Formula.finiteGraphPairs n).realize (C.expand (R.addEdge E)) t ↔
      ∀ j : Fin n, E (t (Fin.castAdd n j)) (t (Fin.natAdd n j)) := by
  change (∀ j : ℕ, (if h : j<n then Formula.finiteEdge (Fin.castAdd n ⟨j,h⟩) (Fin.natAdd n ⟨j,h⟩)
    else Formula.truthF).realize (C.expand (R.addEdge E)) t) ↔ _
  constructor
  · intro h j
    have q := h j.val
    rw [dite_eq_left j.isLt] at q
    exact (Formula.realize_finiteEdge C R E _ _ _).mp q
  · intro h j
    split
    · rename_i hj
      exact (Formula.realize_finiteEdge C R E _ _ _).mpr (h ⟨j,hj⟩)
    · exact Formula.realize_truthF _ t

def Formula.finitePairElementarity {n : ℕ} (p : Formula n) : Formula 0 :=
  ((Formula.finiteGraphPairs n).gImp
    (((p.changeTape (·+5)).renameSlots (Fin.castAdd n)).gIff
     (p.interpretFiniteTape.renameSlots (Fin.natAdd n)))).universalClosure

theorem Formula.realize_finitePairElementarity {D : Type u} (C : FiniteTapeCodec D)
    (R : RelationTape D) (E : D → D → Prop) {n : ℕ} (p : Formula n) :
    p.finitePairElementarity.realize (C.expand (R.addEdge E)) Fin.elim0 ↔
      ∀ (t s : Fin n → D), (∀ i, E (t i) (s i)) →
        (p.realize R t ↔ p.realize C.interpret s) := by
  rw [Formula.finitePairElementarity,Formula.realize_universalClosure]
  simp only [Formula.realize_gImp, Formula.realize_gIff, Formula.realize_finiteGraphPairs,
    Formula.realize_renameSlots, Formula.realize_changeTape R _ _ (C.expand_addEdge_old R E),
    Formula.realize_interpretFiniteTape]
  constructor
  · intro h t s hts
    let v := Fin.append t s
    have h1 : v ∘ Fin.castAdd n = t := funext (Fin.append_left t s)
    have h2 : v ∘ Fin.natAdd n = s := funext (Fin.append_right t s)
    have h3 (i : Fin n) : E (v (Fin.castAdd n i)) (v (Fin.natAdd n i)) := by
      simpa only [v,Fin.append_left,Fin.append_right] using hts i
    exact h2 ▸ h1 ▸ h v h3
  · intro h t ht
    exact h _ _ ht

def graphTotalAxiom : Formula 0 := ((Formula.finiteEdge (0 : Fin 2) 1).existsOne).allOne

def graphFunctionalAxiom : Formula 0 :=
  (((Formula.finiteEdge (0 : Fin 3) 1).gAnd (Formula.finiteEdge 0 2)).gImp
    (.equal 1 2)).universalClosure

def graphInjectiveAxiom : Formula 0 :=
  (((Formula.finiteEdge (0 : Fin 3) 2).gAnd (Formula.finiteEdge 1 2)).gImp
    (.equal 0 1)).universalClosure

def graphNonSurjectiveAxiom : Formula 0 := ((Formula.finiteEdge (1 : Fin 2) 0).neg.allOne).existsOne

theorem realize_graphTotalAxiom {D : Type u} (C : FiniteTapeCodec D)
    (R : RelationTape D) (E : D → D → Prop) :
    graphTotalAxiom.realize (C.expand (R.addEdge E)) Fin.elim0 ↔ ∀ a, ∃ b, E a b := by
  rw [graphTotalAxiom, Formula.realize_allOne]
  apply forall_congr'
  intro a
  change (∃ b : D, (Formula.finiteEdge (0 : Fin 2) 1).realize _ (Fin.snoc (Fin.snoc Fin.elim0 a) b)) ↔ _
  simp only [Formula.realize_finiteEdge]
  exact Iff.rfl

theorem realize_graphFunctionalAxiom {D : Type u} (C : FiniteTapeCodec D)
    (R : RelationTape D) (E : D → D → Prop) :
    graphFunctionalAxiom.realize (C.expand (R.addEdge E)) Fin.elim0 ↔
      ∀ a b c, E a b → E a c → b=c := by
  rw [graphFunctionalAxiom,Formula.realize_universalClosure]
  simp only [Formula.realize_gImp,Formula.realize_gAnd,Formula.realize_finiteEdge,Formula.realize]
  exact ⟨fun h a b c hab hac => h ![a,b,c] ⟨hab,hac⟩,fun h t ⟨hab,hac⟩ => h _ _ _ hab hac⟩

theorem realize_graphInjectiveAxiom {D : Type u} (C : FiniteTapeCodec D)
    (R : RelationTape D) (E : D → D → Prop) :
    graphInjectiveAxiom.realize (C.expand (R.addEdge E)) Fin.elim0 ↔
      ∀ a b c, E a c → E b c → a=b := by
  rw [graphInjectiveAxiom,Formula.realize_universalClosure]
  simp only [Formula.realize_gImp,Formula.realize_gAnd,Formula.realize_finiteEdge,Formula.realize]
  exact ⟨fun h a b c hac hbc => h ![a,b,c] ⟨hac,hbc⟩,fun h t ⟨hac,hbc⟩ => h _ _ _ hac hbc⟩

theorem realize_graphNonSurjectiveAxiom {D : Type u} (C : FiniteTapeCodec D)
    (R : RelationTape D) (E : D → D → Prop) :
    graphNonSurjectiveAxiom.realize (C.expand (R.addEdge E)) Fin.elim0 ↔ ∃ b, ∀ a, ¬ E a b := by
  change (∃ b : D, ((Formula.finiteEdge (1 : Fin 2) 0).neg.allOne).realize
    (C.expand (R.addEdge E)) (Fin.snoc Fin.elim0 b)) ↔ _
  apply exists_congr
  intro b
  rw [Formula.realize_allOne]
  simp only [Formula.realize,Formula.realize_finiteEdge]
  exact Iff.rfl

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.Formula.realize_finitePairElementarity
#print axioms InvariantsUniversality.GregoryFragment.realize_graphNonSurjectiveAxiom
