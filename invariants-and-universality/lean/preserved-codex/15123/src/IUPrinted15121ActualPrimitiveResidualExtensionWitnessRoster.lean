import IUPrinted15121ActualNonemptyPowerResidualClassExactlyOriginalGraphHornTheory

open Set FirstOrder

namespace InvariantsUniversality.ResidualDetector

universe u v
noncomputable section

variable {σ : Signature.{v}} {G A : Type u} [AlgebraOf σ G] [AlgebraOf σ A]

/-- An actual primitive matrix in the finitary algebraic language:
finite positive equations and finite negated equations, with
parameters first and the newly sought witnesses second. -/
structure ActualPrimitiveMatrix (σ : Signature.{v}) (n m : ℕ) where
  positive : Finset (Term σ (Fin n ⊕ Fin m) × Term σ (Fin n ⊕ Fin m))
  negative : Finset (Term σ (Fin n ⊕ Fin m) × Term σ (Fin n ⊕ Fin m))

namespace ActualPrimitiveMatrix
variable {n m : ℕ} (φ : ActualPrimitiveMatrix σ n m)

def positiveAt (a : Fin n → G) (b : Fin m → G) : Prop :=
  ∀ q ∈ φ.positive, q.1.eval (Sum.elim a b) = q.2.eval (Sum.elim a b)

def negativeAt (q : Term σ (Fin n ⊕ Fin m) × Term σ (Fin n ⊕ Fin m))
    (a : Fin n → G) (b : Fin m → G) : Prop :=
  q.1.eval (Sum.elim a b) ≠ q.2.eval (Sum.elim a b)

def realizesAt (a : Fin n → G) (b : Fin m → G) : Prop :=
  φ.positiveAt a b ∧ ∀ q ∈ φ.negative, negativeAt q a b

private theorem readTerm {H : Type u} [AlgebraOf σ H] (f : Hom σ G H)
    (t : Term σ (Fin n ⊕ Fin m)) (a : Fin n → G) (b : Fin m → G) :
    f.toFun (t.eval (Sum.elim a b)) = t.eval (Sum.elim (f.toFun ∘ a) (f.toFun ∘ b)) :=
  (Term.eval_hom f t (Sum.elim a b)).trans
    (congrArg (fun v : Fin n ⊕ Fin m → H => t.eval v) (funext (fun i => by cases i <;> rfl)))

private theorem mapPositive {H : Type u} [AlgebraOf σ H] (f : Hom σ G H)
    (a : Fin n → G) (b : Fin m → G) (h : φ.positiveAt a b) :
    φ.positiveAt (f.toFun ∘ a) (f.toFun ∘ b) := by
  intro q hq
  exact (readTerm f q.1 a b).symm.trans
    ((congrArg f.toFun (h q hq)).trans (readTerm f q.2 a b))

/-- Three distinct roles for actual maps into A: one ensures a
nonempty coordinate index, one separates any unequal old pair, and
one realizes each original negative atom. All have the same positive
matrix, and their local witness tuple may vary with the coordinate. -/
def CompatibleWitnessRoster (a : Fin n → G) : Prop :=
  (∃ (f : Hom σ G A) (b : Fin m → A), φ.positiveAt (f.toFun ∘ a) b) ∧
  (∀ x y : G, x ≠ y → ∃ (f : Hom σ G A) (b : Fin m → A),
    φ.positiveAt (f.toFun ∘ a) b ∧ f.toFun x ≠ f.toFun y) ∧
  (∀ q ∈ φ.negative, ∃ (f : Hom σ G A) (b : Fin m → A),
    φ.positiveAt (f.toFun ∘ a) b ∧ negativeAt q (f.toFun ∘ a) b)

def CanRealizeInResidualExtension (a : Fin n → G) : Prop :=
  ∃ (H : Type u) (hi : AlgebraOf σ H),
    let _ : AlgebraOf σ H := hi
    IsResidualOf σ A H ∧ ∃ (j : Hom σ G H) (b : Fin m → H),
      Function.Injective j.toFun ∧ φ.realizesAt (j.toFun ∘ a) b

/-- The primitive extension obstruction is an actual product
calculation, not an amalgamation assumption. In particular one
need not realize all negative atoms at a single A-coordinate. -/
theorem can_realize_iff_actual_witness_roster (a : Fin n → G) :
    φ.CanRealizeInResidualExtension (A := A) a ↔ φ.CompatibleWitnessRoster (A := A) a := by
  classical
  constructor
  · rintro ⟨H,hi,hH,j,b,hj,hφ⟩
    let _ : AlgebraOf σ H := hi
    obtain ⟨I,⟨i⟩,e,he⟩ := hH
    let one (l : I) : Hom σ H A :=
      ⟨fun x => e.toFun x l,fun o x => congrFun (e.preserves o x) l⟩
    let f (l : I) := BooleanPower.compose (one l) j
    let t (l : I) (k : Fin m) := (one l).toFun (b k)
    have hPos (l : I) : φ.positiveAt ((f l).toFun ∘ a) (t l) :=
      mapPositive φ (one l) (j.toFun ∘ a) b hφ.1
    refine ⟨⟨f i,t i,hPos i⟩,?_,?_⟩
    · intro x y hxy
      have hs : ∃ l, (f l).toFun x ≠ (f l).toFun y := by
        by_contra hn
        exact hxy (hj (he (funext (fun l => Classical.byContradiction (fun h => hn ⟨l,h⟩)))))
      obtain ⟨l,hl⟩ := hs
      exact ⟨f l,t l,hPos l,hl⟩
    · intro q hq
      have hNeg := hφ.2 q hq
      have hs : ∃ l, (one l).toFun (q.1.eval (Sum.elim (j.toFun ∘ a) b)) ≠
          (one l).toFun (q.2.eval (Sum.elim (j.toFun ∘ a) b)) := by
        by_contra hn
        exact hNeg (he (funext (fun l => Classical.byContradiction (fun h => hn ⟨l,h⟩))))
      obtain ⟨l,hl⟩ := hs
      refine ⟨f l,t l,hPos l,fun eq => hl ?_⟩
      exact (readTerm (one l) q.1 (j.toFun ∘ a) b).trans
        (eq.trans (readTerm (one l) q.2 (j.toFun ∘ a) b).symm)
  · rintro ⟨hBase,hSep,hNeg⟩
    let I := {q : Hom σ G A × (Fin m → A) // φ.positiveAt (q.1.toFun ∘ a) q.2}
    have hI : Nonempty I := by
      obtain ⟨f,b,h⟩ := hBase
      exact ⟨⟨(f,b),h⟩⟩
    let j : Hom σ G (I → A) :=
      ⟨fun x i => i.val.1.toFun x,fun o x => funext (fun i => i.val.1.preserves o x)⟩
    let b (i : Fin m) (q : I) := q.val.2 i
    let ident : Hom σ (I → A) (I → A) := ⟨id,fun _ _ => rfl⟩
    refine ⟨I → A,inferInstance,⟨I,hI,ident,fun _ _ h => h⟩,j,b,?_,?_,?_⟩
    · intro x y h
      by_contra neq
      obtain ⟨f,t,ht,hs⟩ := hSep x y neq
      exact hs (congrFun h ⟨(f,t),ht⟩)
    · intro q hq
      funext i
      let ev : Hom σ (I → A) A := ⟨fun x => x i,fun _ _ => rfl⟩
      exact (readTerm ev q.1 (j.toFun ∘ a) b).trans
        ((i.property q hq).trans (readTerm ev q.2 (j.toFun ∘ a) b).symm)
    · intro q hq he
      obtain ⟨f,t,ht,hn⟩ := hNeg q hq
      let i : I := ⟨(f,t),ht⟩
      let ev : Hom σ (I → A) A := ⟨fun x => x i,fun _ _ => rfl⟩
      exact hn ((readTerm ev q.1 (j.toFun ∘ a) b).symm.trans
        ((congrArg ev.toFun he).trans (readTerm ev q.2 (j.toFun ∘ a) b)))

end ActualPrimitiveMatrix
end
end InvariantsUniversality.ResidualDetector

#print axioms InvariantsUniversality.ResidualDetector.ActualPrimitiveMatrix.can_realize_iff_actual_witness_roster
