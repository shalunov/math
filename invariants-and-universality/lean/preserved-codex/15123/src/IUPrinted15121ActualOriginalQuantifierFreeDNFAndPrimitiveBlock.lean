import IUPrinted15121ActualPrimitiveAndExistentialBlockerFormulasInOriginalLanguage
import Mathlib.Tactic.Tauto

/-! Exact finite primitive disjunction for a quantifier-free matrix of
the unchanged original language. Positive and negative matrices keep
both the original parameter and witness assignments. -/

namespace InvariantsUniversality.ResidualDetector

universe u v w
noncomputable section

variable {σ : Signature.{v}}

def originalOperationTerm {V : Type w} :
    σ.actualFirstOrderLanguage.Term V → Term σ V
  | .var x => .var x
  | .func f ts => .app f.val (fun i => originalOperationTerm (ts (Fin.cast f.property i)))

theorem originalOperationTerm_eval {V : Type w} {X : Type u} [AlgebraOf σ X]
    (t : σ.actualFirstOrderLanguage.Term V) (a : V→X) :
    (originalOperationTerm t).eval a = t.realize a := by
  induction t with
  | var i => rfl
  | func f ts ih =>
    exact congrArg (AlgebraOf.eval (σ:=σ) (A:=X) f.val)
      (funext fun i => ih (Fin.cast f.property i))

structure ActualSignedTermConjunction (σ : Signature.{v}) (V : Type w) where
  positive : List (Term σ V × Term σ V)
  negative : List (Term σ V × Term σ V)

namespace ActualSignedTermConjunction

variable {V : Type w}

def identity : ActualSignedTermConjunction σ V := ⟨[],[]⟩

def combine (p q : ActualSignedTermConjunction σ V) : ActualSignedTermConjunction σ V :=
  ⟨p.positive ++ q.positive,p.negative ++ q.negative⟩

def Realize {X : Type u} [AlgebraOf σ X]
    (p : ActualSignedTermConjunction σ V) (a : V→X) : Prop :=
  (∀ q ∈ p.positive, q.1.eval a = q.2.eval a) ∧
  (∀ q ∈ p.negative, q.1.eval a ≠ q.2.eval a)

theorem realize_combine {X : Type u} [AlgebraOf σ X]
    (p q : ActualSignedTermConjunction σ V) (a : V→X) :
    (p.combine q).Realize a ↔ p.Realize a ∧ q.Realize a := by
  constructor
  · intro h
    exact ⟨⟨fun t ht => h.1 t (List.mem_append.mpr (.inl ht)),
      fun t ht => h.2 t (List.mem_append.mpr (.inl ht))⟩,
      ⟨fun t ht => h.1 t (List.mem_append.mpr (.inr ht)),
      fun t ht => h.2 t (List.mem_append.mpr (.inr ht))⟩⟩
  · rintro ⟨h₁,h₂⟩
    constructor
    · intro t ht
      exact (List.mem_append.mp ht).elim (h₁.1 t) (h₂.1 t)
    · intro t ht
      exact (List.mem_append.mp ht).elim (h₁.2 t) (h₂.2 t)

end ActualSignedTermConjunction

abbrev ActualOperationDNF (σ : Signature.{v}) (V : Type w) :=
  List (ActualSignedTermConjunction σ V)

namespace ActualOperationDNF

variable {V : Type w}

def Realize {X : Type u} [AlgebraOf σ X] (ps : ActualOperationDNF σ V) (a : V→X) : Prop :=
  ∃ p ∈ ps,p.Realize a

def product (ps qs : ActualOperationDNF σ V) : ActualOperationDNF σ V :=
  ps.flatMap fun p => qs.map (p.combine)

theorem realize_append {X : Type u} [AlgebraOf σ X]
    (ps qs : ActualOperationDNF σ V) (a : V→X) :
    Realize (ps ++ qs) a ↔ Realize ps a ∨ Realize qs a := by
  simp only [Realize,List.mem_append]
  constructor
  · rintro ⟨p,h|h,hp⟩
    · exact .inl ⟨p,h,hp⟩
    · exact .inr ⟨p,h,hp⟩
  · rintro (⟨p,h,hp⟩ | ⟨p,h,hp⟩)
    · exact ⟨p,.inl h,hp⟩
    · exact ⟨p,.inr h,hp⟩

theorem realize_product {X : Type u} [AlgebraOf σ X]
    (ps qs : ActualOperationDNF σ V) (a : V→X) :
    (product ps qs).Realize a ↔ Realize ps a ∧ Realize qs a := by
  constructor
  · rintro ⟨c,hc,ha⟩
    obtain ⟨p,hp,hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hc
    have h := (ActualSignedTermConjunction.realize_combine p q a).mp ha
    exact ⟨⟨p,hp,h.1⟩,⟨q,hq,h.2⟩⟩
  · rintro ⟨⟨p,hp,ha⟩,⟨q,hq,hb⟩⟩
    exact ⟨p.combine q,List.mem_flatMap.mpr ⟨p,hp,List.mem_map.mpr ⟨q,hq,rfl⟩⟩,
      (ActualSignedTermConjunction.realize_combine p q a).mpr ⟨ha,hb⟩⟩

/-- Primary and negated primitive disjunctions. The arbitrary output on
quantified nodes is not used: the realization theorem requires IsQF. -/
def actualSignedDNF {α : Type w} :
    {n : ℕ} → σ.actualFirstOrderLanguage.BoundedFormula α n →
      ActualOperationDNF σ (α ⊕ Fin n) × ActualOperationDNF σ (α ⊕ Fin n)
  | _,.falsum => ([],[.identity])
  | _,.equal l r =>
    let x := (originalOperationTerm l,originalOperationTerm r)
    ([⟨[x],[]⟩],[⟨[],[x]⟩])
  | _,.rel r _ => Empty.elim r
  | _,.imp p q =>
    let a := actualSignedDNF p
    let b := actualSignedDNF q
    (a.2 ++ b.1, a.1.product b.2)
  | _,.all _ => ([],[])

theorem actualSignedDNF_exact {α : Type w} {n : ℕ}
    {φ : σ.actualFirstOrderLanguage.BoundedFormula α n} (hφ : φ.IsQF)
    {X : Type u} [AlgebraOf σ X] (a : α→X) (s : Fin n→X) :
    ((actualSignedDNF φ).1.Realize (Sum.elim a s) ↔ φ.Realize a s) ∧
    ((actualSignedDNF φ).2.Realize (Sum.elim a s) ↔ ¬φ.Realize a s) := by
  classical
  induction hφ with
  | falsum =>
    simp [actualSignedDNF,Realize,ActualSignedTermConjunction.Realize,
      ActualSignedTermConjunction.identity,FirstOrder.Language.BoundedFormula.Realize]
  | of_isAtomic h =>
    cases h with
    | equal l r =>
      simp only [FirstOrder.Language.BoundedFormula.realize_bdEqual]
      simp [actualSignedDNF,Realize,ActualSignedTermConjunction.Realize,
        FirstOrder.Language.Term.bdEqual,originalOperationTerm_eval]
    | rel r _ => exact Empty.elim r
  | imp h₁ h₂ ih₁ ih₂ =>
    simp only [actualSignedDNF,realize_append,realize_product,ih₁.1,ih₁.2,ih₂.1,ih₂.2,
      FirstOrder.Language.BoundedFormula.realize_imp]
    tauto

end ActualOperationDNF

namespace ActualPrimitiveMatrix

variable {n m : ℕ}

def ofActualSignedConjunction (d : ActualSignedTermConjunction σ (Fin n ⊕ Fin m)) :
    ActualPrimitiveMatrix σ n m := by
  classical
  exact ⟨d.positive.toFinset,d.negative.toFinset⟩

theorem realizesAt_ofActualSignedConjunction {X : Type u} [AlgebraOf σ X]
    (d : ActualSignedTermConjunction σ (Fin n ⊕ Fin m)) (a : Fin n→X) (b : Fin m→X) :
    (ofActualSignedConjunction d).realizesAt a b ↔ d.Realize (Sum.elim a b) := by
  classical
  simp only [ofActualSignedConjunction,realizesAt,positiveAt,negativeAt,
    ActualSignedTermConjunction.Realize,List.mem_toFinset]

def actualPrimitiveDisjuncts
    (φ : σ.actualFirstOrderLanguage.BoundedFormula (Fin n) m) :
    List (ActualPrimitiveMatrix σ n m) :=
  (ActualOperationDNF.actualSignedDNF φ).1.map ofActualSignedConjunction

theorem actualPrimitiveDisjuncts_exact {X : Type u} [AlgebraOf σ X]
    (φ : σ.actualFirstOrderLanguage.BoundedFormula (Fin n) m) (hq : φ.IsQF)
    (a : Fin n → X) (b : Fin m → X) :
    φ.Realize a b ↔ ∃ d ∈ actualPrimitiveDisjuncts φ,d.realizesAt a b := by
  rw [←(ActualOperationDNF.actualSignedDNF_exact hq a b).1]
  simp only [actualPrimitiveDisjuncts,ActualOperationDNF.Realize,List.mem_map]
  constructor
  · rintro ⟨p,hp,hR⟩
    exact ⟨_,⟨p,hp,rfl⟩,(realizesAt_ofActualSignedConjunction p a b).mpr hR⟩
  · rintro ⟨_,⟨p,hp,rfl⟩,hR⟩
    exact ⟨p,hp,(realizesAt_ofActualSignedConjunction p a b).mp hR⟩

/-- The exact receiver for a primitive-reflection hypothesis. The same
parameters and actual witness count are used; no fresh algebra is selected. -/
theorem actualExistentialBlock_primitives_exact {X : Type u} [AlgebraOf σ X]
    (φ : σ.actualFirstOrderLanguage.BoundedFormula (Fin n) m) (hq : φ.IsQF)
    (a : Fin n → X) :
    φ.exs.Realize a ↔
      ∃ d ∈ actualPrimitiveDisjuncts φ,d.originalPrimitiveFormula.Realize a := by
  rw [FirstOrder.Language.BoundedFormula.realize_exs]
  constructor
  · rintro ⟨b,hR⟩
    obtain ⟨d,hd,hdb⟩ := (actualPrimitiveDisjuncts_exact φ hq a b).mp hR
    exact ⟨d,hd,(d.originalPrimitiveFormula_realize_iff a).mpr ⟨b,hdb⟩⟩
  · rintro ⟨d,hd,hR⟩
    obtain ⟨b,hdb⟩ := (d.originalPrimitiveFormula_realize_iff a).mp hR
    exact ⟨b,(actualPrimitiveDisjuncts_exact φ hq a b).mpr ⟨d,hd,hdb⟩⟩

end ActualPrimitiveMatrix

end
end InvariantsUniversality.ResidualDetector
