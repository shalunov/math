import IUPrinted15121ActualNativeNonemptyCompanionExistsAndModelComplete

/-! The affine realization used in the abelian case of §15.12.4. -/

namespace InvariantsUniversality.ResidualDetector.AtomicTest

open ActualDifferenceTerm

universe u v

/-- A residual algebra inherits the abelian term condition and Mal'cev
identities coordinatewise. For any origin, its additive group is locally
finite and each original operation has additive coefficients. -/
theorem affine_model {σ : Signature.{v}} {A M : Type u} [AlgebraOf σ A] [AlgebraOf σ M]
    [Finite A] [Nonempty M] {T : Set (Equation σ)}
    (hA : ModelsEquations T A) (hT : EquationsCongruenceModular T A)
    (hAb : TermAbelian σ A) (hM : IsResidualOf σ A M) :
    ∃ G : AddCommGroup M,
      let _ : AddCommGroup M := G
      (∀ s : Finset M, ∃ H : AddSubgroup M, Finite H ∧ ∀ x ∈ s, x ∈ H) ∧
      (∀ p : σ.Op, ∃ (c : M) (t : Fin (σ.arity p) → M →+ M),
        ∀ x : Fin (σ.arity p) → M, AlgebraOf.eval p x = c + ∑ i, t i (x i)) := by
  classical
  obtain ⟨I,_,e,he⟩ := hM
  let f (i : I) : Hom σ M A :=
    ⟨fun x => e.toFun x i, fun p a => congrFun (e.preserves p a) i⟩
  have sep {x y : M} (h : ∀ i, (f i).toFun x = (f i).toFun y) : x = y :=
    he (funext h)
  have hAbM : TermAbelian σ M := by
    intro m n t x x' y y' h
    exact sep fun i => (f i).ker_termAbelianModulo hAb t x x' y y'
      (congrArg (f i).toFun h)
  obtain ⟨d,hl,hr⟩ := exists_actual_malcev_term_of_modular_abelian hA hT hAb
  have read (i : I) (x y z : M) :
      (f i).toFun (eval3 d x y z) = eval3 d ((f i).toFun x) ((f i).toFun y) ((f i).toFun z) :=
    (Term.eval_hom (f i) d ![x,y,z]).trans
      (congrArg (fun a : Fin 3 → A => d.eval a) (funext (fun j => by fin_cases j <;> rfl)))
  have hd : Malcev d M :=
    ⟨fun x z => sep fun i => (read i x x z).trans (hl _ _),
     fun x y => sep fun i => (read i x y y).trans (hr _ _)⟩
  obtain ⟨o⟩ := ‹Nonempty M›
  let G := actualOriginGroup hAbM d hd o
  refine ⟨G, ?_, actual_affine_operation_formula hAbM d hd o⟩
  intro s
  -- A coordinate pattern records its values at the origin and on s.
  let pat (i : I) : A × (s → A) := ((f i).toFun o, fun x => (f i).toFun x.val)
  let same (x : M) := ∀ i j, pat i = pat j → (f i).toFun x = (f j).toFun x
  have horigin : same o := fun _ _ h => congrArg Prod.fst h
  have closed {x y z : M} (hx : same x) (hy : same y) (hz : same z) :
      same (eval3 d x y z) := by
    intro i j h
    rw [read, read, hx i j h, hy i j h, hz i j h]
  let H : AddSubgroup M :=
    { carrier := {x | same x}
      zero_mem' := horigin
      add_mem' := fun hx hy => closed hx horigin hy
      neg_mem' := fun hx => closed horigin hx horigin }
  refine ⟨H, ?_, fun x hx i j hij => congrFun (congrArg Prod.snd hij) ⟨x,hx⟩⟩
  -- Evaluate at one coordinate for each realized pattern. These finitely
  -- many values determine an element of H by separation.
  let rep (p : Set.range pat) : I := p.property.choose
  let code (x : H) (p : Set.range pat) : A := (f (rep p)).toFun x.val
  refine Finite.of_injective code ?_
  intro x y h
  apply Subtype.ext
  apply sep
  intro i
  let p : Set.range pat := ⟨pat i,i,rfl⟩
  have hi : pat (rep p) = pat i := p.property.choose_spec
  exact (x.property _ _ hi).symm.trans ((congrFun h p).trans (y.property _ _ hi))

end InvariantsUniversality.ResidualDetector.AtomicTest

#print axioms InvariantsUniversality.ResidualDetector.AtomicTest.affine_model
