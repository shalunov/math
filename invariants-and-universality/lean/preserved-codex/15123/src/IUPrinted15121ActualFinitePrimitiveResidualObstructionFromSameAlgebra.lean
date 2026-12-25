import IUPrinted15121ActualPrimitiveResidualExtensionWitnessRoster
import Mathlib.Data.Finset.Union

open Set

namespace InvariantsUniversality.ResidualDetector.ActualPrimitiveMatrix

universe u v
noncomputable section

variable {σ : Signature.{v}} {A G : Type u} [AlgebraOf σ A] [AlgebraOf σ G]
variable {n m : ℕ} (φ : ActualPrimitiveMatrix σ n m)

/-- The literal roles whose failure can block one primitive extension. -/
inductive Role (G : Type u) where
  | nonempty
  | separate (x y : G) (hx : x ≠ y)
  | negative (q : Term σ (Fin n ⊕ Fin m) × Term σ (Fin n ⊕ Fin m)) (hq : q ∈ φ.negative)

def Role.accepts {φ : ActualPrimitiveMatrix σ n m}
    (r : φ.Role G) (a : Fin n → G) (f : G → A) (b : Fin m → A) : Prop :=
  φ.positiveAt (f ∘ a) b ∧
    match r with
    | .nonempty => True
    | .separate x y _ => f x ≠ f y
    | .negative q _ => negativeAt q (f ∘ a) b

theorem actual_roster_iff_named_roles (a : Fin n → G) :
    φ.CompatibleWitnessRoster (A := A) a ↔
      ∀ r : φ.Role G, ∃ (f : Hom σ G A) (b : Fin m → A), r.accepts a f.toFun b := by
  constructor
  · rintro ⟨hp,hs,hn⟩ r
    cases r with
    | nonempty =>
      obtain ⟨f,b,h⟩ := hp
      exact ⟨f,b,h,trivial⟩
    | separate x y h => exact hs x y h
    | negative q h => exact hn q h
  · intro h
    obtain ⟨f,b,hp,_⟩ := h Role.nonempty
    exact ⟨⟨f,b,hp⟩,fun x y ne => h (Role.separate x y ne),fun q hq => h (Role.negative q hq)⟩

private theorem term_continuous_in_actual_map [TopologicalSpace A] [DiscreteTopology A]
    (a : Fin n → G) (b : Fin m → A) (t : Term σ (Fin n ⊕ Fin m)) :
    Continuous (fun f : G → A => t.eval (Sum.elim (f ∘ a) b)) := by
  induction t with
  | var i =>
    cases i with
    | inl i => exact continuous_apply (a i)
    | inr i => exact continuous_const
  | app o ts ih =>
    have hEval : Continuous (fun s : Fin (σ.arity o) → A => AlgebraOf.eval o s) :=
      continuous_of_discreteTopology
    exact hEval.comp (continuous_pi ih)

private theorem role_accepts_closed [TopologicalSpace A] [DiscreteTopology A]
    {φ : ActualPrimitiveMatrix σ n m} (r : φ.Role G) (a : Fin n → G) (b : Fin m → A) :
    IsClosed {f : G → A | r.accepts a f b} := by
  have hPos : IsClosed {f : G → A | φ.positiveAt (f ∘ a) b} := by
    have eq : {f : G → A | φ.positiveAt (f ∘ a) b} =
        ⋂ q, ⋂ (_ : q ∈ φ.positive),
          {f : G → A | q.1.eval (Sum.elim (f ∘ a) b) = q.2.eval (Sum.elim (f ∘ a) b)} := by
      ext f
      simp only [Set.mem_ofPred_eq,Set.mem_iInter,positiveAt]
    rw [eq]
    exact isClosed_iInter (fun q => isClosed_iInter (fun _ =>
      isClosed_eq (term_continuous_in_actual_map a b q.1) (term_continuous_in_actual_map a b q.2)))
  cases r with
  | nonempty =>
    exact hPos.inter isClosed_univ
  | separate x y _ =>
    have hxy : Continuous (fun f : G → A => (f x,f y)) :=
      (continuous_apply x).prodMk (continuous_apply y)
    exact hPos.inter ((isClosed_discrete {p : A × A | p.1 ≠ p.2}).preimage hxy)
  | negative q _ =>
    exact hPos.inter ((isClosed_discrete {p : A × A | p.1 ≠ p.2}).preimage
      ((term_continuous_in_actual_map a b q.1).prodMk (term_continuous_in_actual_map a b q.2)))

/-- A failed primitive extension already has an actual finite
obstruction from the operation table of the same G. It blocks one
original role, for all witness values in the finite generator A. -/
theorem actual_finite_primitive_extension_obstruction [Finite A]
    (a : Fin n → G) (h : ¬ φ.CanRealizeInResidualExtension (A := A) a) :
    ∃ (r : φ.Role G) (s : Finset (ActualDiagramClause σ G)),
      ∀ (f : G → A) (b : Fin m → A), (∀ q ∈ s, SatisfiesActualDiagramClause q f) →
        ¬ r.accepts a f b := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  have hRoles : ¬ ∀ r : φ.Role G, ∃ (f : Hom σ G A) (b : Fin m → A), r.accepts a f.toFun b :=
    fun hR => h ((φ.can_realize_iff_actual_witness_roster a).2 ((φ.actual_roster_iff_named_roles a).2 hR))
  obtain ⟨r,hr⟩ := not_forall.mp hRoles
  have localObstruction (b : Fin m → A) :
      ∃ s : Finset (ActualDiagramClause σ G),
        ¬ ∃ f : G → A, r.accepts a f b ∧ ∀ q ∈ s, SatisfiesActualDiagramClause q f := by
    by_contra impossible
    have fip (s : Finset (ActualDiagramClause σ G)) :
        ∃ f : G → A, r.accepts a f b ∧ ∀ q ∈ s, SatisfiesActualDiagramClause q f :=
      Classical.byContradiction (fun hn => impossible ⟨s,hn⟩)
    have closed : let _ : TopologicalSpace A := ⊥; IsClosed {f : G → A | r.accepts a f b} := by
      let _ : TopologicalSpace A := ⊥
      let _ : DiscreteTopology A := ⟨rfl⟩
      exact role_accepts_closed r a b
    obtain ⟨f,hf⟩ := actualHomWithOptionalCondition (fun f => r.accepts a f b) closed fip
    exact hr ⟨f,b,hf⟩
  let part (b : Fin m → A) := Classical.choose (localObstruction b)
  let s := Finset.univ.biUnion part
  refine ⟨r,s,fun f b hf hP => ?_⟩
  exact (Classical.choose_spec (localObstruction b)) ⟨f,hP,fun q hq =>
    hf q (Finset.mem_biUnion.2 ⟨b,Finset.mem_univ b,hq⟩)⟩

end
end InvariantsUniversality.ResidualDetector.ActualPrimitiveMatrix

#print axioms InvariantsUniversality.ResidualDetector.ActualPrimitiveMatrix.actual_finite_primitive_extension_obstruction
