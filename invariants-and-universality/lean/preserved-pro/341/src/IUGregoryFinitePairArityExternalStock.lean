import IUGregoryConditionalAdmissibleExpansion
import Mathlib.Tactic.FinCases

open Set Function
open scoped Classical
universe u

namespace InvariantsUniversality.GregoryFragment

/-- Exactly five fresh symbols, of their original prescribed arities. -/
def finitePairArity : ℕ→ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 2
  | 4 => 2
  | _ => 0

def finitePairWrongArity (k l : ℕ) : Prop :=
  l<5 ∧ k≠finitePairArity l

def finitePairWrongArityAxiom (k l : ℕ) : Formula 0 :=
  (.relation (n:=k) (k:=k) l id : Formula k).neg.universalClosure

def finitePairArityTheory : Set (Formula 0) :=
  {p | ∃ k l, finitePairWrongArity k l ∧ p=finitePairWrongArityAxiom k l}

theorem finitePairArityTheory_exact {D : Type u} (I : RelationTape D) :
    theoryRealizes finitePairArityTheory I Fin.elim0 ↔
      ∀ k l, finitePairWrongArity k l → ∀ t, ¬I k l t := by
  have read (k l : ℕ) :
      (finitePairWrongArityAxiom k l).realize I Fin.elim0 ↔ ∀ t, ¬I k l t := by
    rw [finitePairWrongArityAxiom,Formula.realize_universalClosure]
    rfl
  constructor
  · intro h k l hk
    exact (read k l).mp (h _ ⟨k,l,hk,rfl⟩)
  · intro h p hp
    obtain ⟨k,l,hKL,e⟩ := hp
    rw [e]
    exact (read k l).mpr (h k l hKL)

namespace RelationTape

def finitePairReadCodec {D : Type u} (I : RelationTape D) : FiniteTapeCodec D where
  zero := fun a=>I 1 0 (fun _=>a)
  next := fun a b=>I 2 1 ![a,b]
  cons := fun a b c=>I 3 2 ![a,b,c]
  table := fun a b=>I 2 3 ![a,b]

def finitePairReadEdge {D : Type u} (I : RelationTape D) (a b : D) : Prop :=
  I 2 4 ![a,b]

private theorem one_eta {D : Type u} (t : Fin 1→D) : (fun _ : Fin 1=>t 0)=t := by
  funext i
  fin_cases i
  rfl

private theorem two_eta {D : Type u} (t : Fin 2→D) : ![t 0,t 1]=t := by
  funext i
  fin_cases i <;> rfl

private theorem three_eta {D : Type u} (t : Fin 3→D) : ![t 0,t 1,t 2]=t := by
  funext i
  fin_cases i <;> rfl

/-- An arity-checked final raw tape is *literally* the canonical
finite-language expansion of its fixed base tape. This is not an
equivalence of just one sentence and hence preserves all saturation. -/
theorem finitePair_expand_eq {D : Type u} (R I : RelationTape D)
    (hBase : finitePairBaseReduct D I=R)
    (hArity : theoryRealizes finitePairArityTheory I Fin.elim0) :
    (I.finitePairReadCodec).expand (R.addEdge I.finitePairReadEdge)=I := by
  have hBad := (finitePairArityTheory_exact I).mp hArity
  funext k l t
  apply propext
  by_cases old : 5≤l
  · obtain ⟨n,rfl⟩ : ∃ n,l=n+5 := ⟨l-5,by omega⟩
    rw [← hBase]
    exact (I.finitePairReadCodec).expand_addEdge_old _ _ k n t
  · rcases l with _ | _ | _ | _ | _ | l
    all_goals try omega
    all_goals
      rcases k with _ | _ | _ | _ | k
      all_goals first
        | (change I 1 0 (fun _=>t 0) ↔ I 1 0 t; rw [one_eta])
        | (change I 2 1 ![t 0,t 1] ↔ I 2 1 t; rw [two_eta])
        | (change I 3 2 ![t 0,t 1,t 2] ↔ I 3 2 t; rw [three_eta])
        | (change I 2 3 ![t 0,t 1] ↔ I 2 3 t; rw [two_eta])
        | (change I 2 4 ![t 0,t 1] ↔ I 2 4 t; rw [two_eta])
        | exact ⟨fun h=>False.elim (show False from h),fun h=>
            (hBad _ _ ⟨by decide,by simp [finitePairArity]⟩ t h).elim⟩

end RelationTape

theorem finitePairArityTheory_canonical {D : Type u} (R : RelationTape D)
    (C : FiniteTapeCodec D) (E : D→D→Prop) :
    theoryRealizes finitePairArityTheory (C.expand (R.addEdge E)) Fin.elim0 := by
  apply (finitePairArityTheory_exact _).mpr
  intro k l h t
  obtain ⟨hLabel,hWidth⟩ := h
  rcases l with _ | _ | _ | _ | _ | l
  all_goals try omega
  all_goals
    rcases k with _ | _ | _ | _ | k
    all_goals first
      | exact fun hf=>hf
      | exact fun _=>hWidth rfl

def typedFiniteExpansionPairTheory (P : SubformulaFragment) : Set (Formula 0) :=
  finiteExpansionPairTheory P ∪ finitePairArityTheory

theorem typedFiniteExpansionPairTheory_canonical {D : Type u} (P : SubformulaFragment)
    (R : RelationTape D) (C : FiniteTapeCodec D) (E : D→D→Prop)
    (h : theoryRealizes (finiteExpansionPairTheory P) (C.expand (R.addEdge E)) Fin.elim0) :
    theoryRealizes (typedFiniteExpansionPairTheory P) (C.expand (R.addEdge E)) Fin.elim0 :=
  fun p hp => hp.elim (h p) (finitePairArityTheory_canonical R C E p)

theorem typedFiniteExpansionPairTheory_recovers {D : Type u} (P : SubformulaFragment)
    (R I : RelationTape D) (hBase : finitePairBaseReduct D I=R)
    (h : theoryRealizes (typedFiniteExpansionPairTheory P) I Fin.elim0) :
    ∃ (C : FiniteTapeCodec D) (E : D→D→Prop),
      C.expand (R.addEdge E)=I ∧
      theoryRealizes (finiteExpansionPairTheory P) (C.expand (R.addEdge E)) Fin.elim0 := by
  have hArity : theoryRealizes finitePairArityTheory I Fin.elim0 :=
    fun p hp=>h p (Or.inr hp)
  have eq := RelationTape.finitePair_expand_eq R I hBase hArity
  refine ⟨I.finitePairReadCodec,I.finitePairReadEdge,eq,?_⟩
  rw [eq]
  exact fun p hp=>h p (Or.inl hp)

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.finitePairArityTheory_exact
#print axioms InvariantsUniversality.GregoryFragment.RelationTape.finitePair_expand_eq
#print axioms InvariantsUniversality.GregoryFragment.typedFiniteExpansionPairTheory_canonical
#print axioms InvariantsUniversality.GregoryFragment.typedFiniteExpansionPairTheory_recovers
