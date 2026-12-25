import IUPrinted15122ActualModularCoordinateKernel

namespace InvariantsUniversality.ResidualDetector

universe u v w

/-- Original finitary terms, including arity-zero named operations.
Any parameters in a term-condition rectangle can be fixed variables. -/
inductive Term (σ : Signature.{v}) (V : Type u)
  | var : V → Term σ V
  | app : (o : σ.Op) → (Fin (σ.arity o) → Term σ V) → Term σ V

namespace Term

variable {σ : Signature.{v}} {V : Type w} {A D H : Type u}

def eval [AlgebraOf σ A] (t : Term σ V) (a : V → A) : A :=
  match t with
  | .var i => a i
  | .app o terms => AlgebraOf.eval (σ := σ) o (fun i => eval (terms i) a)

variable [AlgebraOf σ A] [AlgebraOf σ D] [AlgebraOf σ H]

theorem eval_hom (h : Hom σ A H) (t : Term σ V) (a : V → A) :
    h.toFun (t.eval a) = t.eval (fun i => h.toFun (a i)) := by
  induction t with
  | var i => rfl
  | app o ts ih =>
    change h.toFun (AlgebraOf.eval (σ := σ) o (fun i => (ts i).eval a)) =
      AlgebraOf.eval (σ := σ) o (fun i => (ts i).eval (fun j => h.toFun (a j)))
    rw [h.preserves o (fun i => (ts i).eval a)]
    exact congrArg (AlgebraOf.eval (σ := σ) (A := H) o) (funext ih)

theorem eval_prod (t : Term σ V) (a : V → A × D) :
    t.eval a = (t.eval (fun i => (a i).1),t.eval (fun i => (a i).2)) := by
  induction t with
  | var i => rfl
  | app o ts ih =>
    change (AlgebraOf.eval (σ := σ) (A := A) o (fun i => ((ts i).eval a).1),
      AlgebraOf.eval (σ := σ) (A := D) o (fun i => ((ts i).eval a).2)) =
      (AlgebraOf.eval (σ := σ) (A := A) o (fun i => (ts i).eval (fun j => (a j).1)),
        AlgebraOf.eval (σ := σ) (A := D) o (fun i => (ts i).eval (fun j => (a j).2)))
    exact Prod.ext
      (congrArg (AlgebraOf.eval (σ := σ) (A := A) o)
        (funext (fun i => congrArg Prod.fst (ih i))))
      (congrArg (AlgebraOf.eval (σ := σ) (A := D) o)
        (funext (fun i => congrArg Prod.snd (ih i))))

theorem eval_three (t : Term σ V) (a : V → A × (A × A)) :
    t.eval a = (t.eval (fun i => (a i).1),t.eval (fun i => (a i).2.1),
      t.eval (fun i => (a i).2.2)) :=
  (eval_prod t a).trans (congrArg (Prod.mk (t.eval (fun i => (a i).1)))
    (eval_prod t (fun i => (a i).2)))

end Term

variable {σ : Signature.{v}} {A H : Type u} [AlgebraOf σ A] [AlgebraOf σ H]

/-- The full rectangular term condition with equality, i.e. the
original abelian condition, not commutativity of the basic operations. -/
def TermAbelian (σ : Signature.{v}) (A : Type u) [AlgebraOf σ A] : Prop :=
  ∀ {m n : ℕ} (t : Term σ (Fin m ⊕ Fin n))
    (x x' : Fin m → A) (y y' : Fin n → A),
    t.eval (Sum.elim x y) = t.eval (Sum.elim x y') →
    t.eval (Sum.elim x' y) = t.eval (Sum.elim x' y')

private def observeSecondFirst (h : Hom σ (A × (A × A)) H) : Hom σ (A × (A × A)) H where
  toFun z := h.toFun (z.2.1,z.1,z.2.2)
  preserves o a := h.preserves o (fun i => ((a i).2.1,(a i).1,(a i).2.2))

/-- Exact modular seam for the printed disjoint coordinates: if the
first and second single-coordinate slices of the actual h:A³→H
are both onto, then H satisfies the full abelian term condition.
The proof does not assume either slice is a homomorphism. -/
theorem actual_two_onto_slices_target_abelian
    [IsModularLattice (Congruence σ (A × (A × A)))] (h : Hom σ (A × (A × A)) H)
    (b₀ c₀ a₀ d₀ : A)
    (hFirst : Function.Surjective (fun a : A => h.toFun (a,b₀,c₀)))
    (hSecond : Function.Surjective (fun b : A => h.toFun (a₀,b,d₀))) :
    TermAbelian σ H := by
  classical
  let r : H → A := fun x => (hFirst x).choose
  let s : H → A := fun y => (hSecond y).choose
  have hr (x : H) : h.toFun (r x,b₀,c₀) = x := (hFirst x).choose_spec
  have hs (y : H) : h.toFun (a₀,s y,d₀) = y := (hSecond y).choose_spec
  intro m n t x x' y y' he
  let f (a : Fin m → H) : A := t.eval (Sum.elim (fun i => r (a i)) (fun _ => a₀))
  let g (b : Fin n → H) : A := t.eval (Sum.elim (fun _ => b₀) (fun i => s (b i)))
  let w : A := t.eval (Sum.elim (fun _ => c₀) (fun _ => d₀))
  let p (a : Fin m → H) (b : Fin n → H) : Fin m ⊕ Fin n → A × (A × A) :=
    Sum.elim (fun i => (r (a i),b₀,c₀)) (fun i => (a₀,s (b i),d₀))
  have hEval (a : Fin m → H) (b : Fin n → H) : t.eval (p a b) = (f a,g b,w) := by
    rw [Term.eval_three]
    apply Prod.ext
    · exact congrArg (fun k : Fin m ⊕ Fin n → A => t.eval k)
        (funext (fun i => by cases i <;> rfl))
    · apply Prod.ext
      · exact congrArg (fun k : Fin m ⊕ Fin n → A => t.eval k)
          (funext (fun i => by cases i <;> rfl))
      · exact congrArg (fun k : Fin m ⊕ Fin n → A => t.eval k)
          (funext (fun i => by cases i <;> rfl))
  have hRead (a : Fin m → H) (b : Fin n → H) :
      h.toFun (f a,g b,w) = t.eval (Sum.elim a b) := by
    calc
      _ = h.toFun (t.eval (p a b)) := congrArg h.toFun (hEval a b).symm
      _ = t.eval (fun i => h.toFun (p a b i)) := Term.eval_hom h t (p a b)
      _ = _ := congrArg (fun k : Fin m ⊕ Fin n → H => t.eval k)
        (funext (fun i => by
          cases i with
          | inl i => exact hr (a i)
          | inr i => exact hs (b i)))
  let h' := observeSecondFirst h
  have e : h'.toFun (g y,f x,w) = h'.toFun (g y',f x,w) :=
    (hRead x y).trans (he.trans (hRead x y').symm)
  have e' : h'.toFun (g y,f x',w) = h'.toFun (g y',f x',w) :=
    (h'.coordinate_kernel_independent_background (g y) (g y') (f x,w) (f x',w)).mp e
  exact (hRead x' y).symm.trans (e'.trans (hRead x' y'))

end InvariantsUniversality.ResidualDetector

#print axioms InvariantsUniversality.ResidualDetector.Term.eval_hom
#print axioms InvariantsUniversality.ResidualDetector.actual_two_onto_slices_target_abelian
