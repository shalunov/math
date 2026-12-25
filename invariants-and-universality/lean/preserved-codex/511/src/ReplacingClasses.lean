import Concrete
import ActualIso
import Inhabited

/-!
Invariants and Universality, Theorem 5.1.1, "Replacing classes".
Source/Independent-Classes.tex, ind:thm:class, lines 42–109.

The reference model B is arbitrary. Its diagonal copy in Up B is used
only to carry out the proof. Output codes record every parameter-free
formula in the original language on every finite tuple.
-/

open FirstOrder
open scoped FirstOrder

namespace IU.Ch5

variable {L : Language.{0,0}} [Countable L.Symbols] {B I : Type}
    [L.Structure B] [Infinite B] {e : L.Formula Bool} {r : I → B}

/-- The output comparison is exactly isomorphism of the original models
of T, with no extra predicate for a block, a type, or a representative. -/
theorem original_comparison (T : L.Theory) [B ⊨ T] (H : Hypotheses e r)
    {U V : Type} (q : Models H.signature U) (z : Models H.signature V) :
    ∃ (N P : L.ElementarySubstructure (Up B)), (N ⊨ T) ∧ (P ⊨ T) ∧
      (∃ f : U → Up B, Function.Injective f ∧ diagram H.signature f = q.val ∧
        (N : Set (Up B)) = Set.range f) ∧
      (∃ g : V → Up B, Function.Injective g ∧ diagram H.signature g = z.val ∧
        (P : Set (Up B)) = Set.range g) ∧
      (Isomorphic q z ↔ Nonempty (N ≃[L] P)) := by
  obtain ⟨f,hf,hq,N,hn,hnT⟩ := H.actual_model T q
  obtain ⟨g,hg,hz,P,hp,hpT⟩ := H.actual_model T z
  refine ⟨N,P,hnT,hpT,⟨f,hf,hq,hn⟩,⟨g,hg,hz,hp⟩,?_⟩
  unfold Isomorphic
  rw [← hq,← hz]
  exact actual_iso L H.signature (fun _ _ _ => Iff.rfl) f g hf hg N P hn hp

/-- Theorem 5.1.1. Choose any countable reference model realizing the
specified types. The matching retains multiplicities. The last clause
uses a separate model of T for each infinite multiplicity demand. -/
theorem replacing_classes [Countable B] [Countable I]
    (T : L.Theory) [B ⊨ T] (complete : T.IsComplete) (H : Hypotheses e r) :
    (∃ A : Reference H.signature (Selected H.signature (Set.range (diag (B := B)))),
      A.B = Set.range diag ∧ Nonempty (A.Domain ≃ ℕ) ∧
      ∃ F : A.Input → Models H.signature A.Domain, Measurable F ∧
        (∀ p, A.Exact p (F p)) ∧
        (∀ p q, Isomorphic (F p) (F q) ↔ A.Matches p q)) ∧
    (∀ i, Nonempty (Component H.signature i)) ∧
    (∀ i q, (∃ p : Component H.signature i, p.val = q) ↔
      LocalTheory H.signature (diag (r i)) q) ∧
    ((∀ i, Admits T e (diag (r i))) →
      ∃ G : Rows H.signature → Models H.signature ℕ, Measurable G ∧
        ∀ x y, ProductJump x y ↔ Isomorphic (G x) (G y)) := by
  have : Infinite (Up B) := Infinite.of_injective diag diag_injective
  obtain ⟨hc,hi,he⟩ := diagonal L H.signature (fun _ _ _ h => h)
  obtain ⟨A,hA⟩ := enumerate H.signature _ hc he
  refine ⟨⟨A,hA,A.enumeration (hA.symm ▸ hi),A.replace H.rich⟩,?_,H.local_criterion,?_⟩
  · intro i
    exact exists_component H.signature (c := diag (r i))
      (H.chosen.mark_iff.mpr fun _ _ _ => Iff.rfl) (H.infinite i)
  · intro demands
    have : Up B ⊨ T := up_model T
    exact product_jump H.rich (fun i => H.chosen.many_of_admits complete i (demands i))

/-- The displayed single jump I(Tₚ)⁺ ≤ᵦ I(T) of Theorem 5.1.1. -/
theorem replacing_classes_single {s : Unit → B}
    (T : L.Theory) [B ⊨ T] (complete : T.IsComplete) (H : Hypotheses e s)
    (demand : Admits T e (diag (s ()))) :
    ∃ G : (ℕ → Component H.signature ()) → Models H.signature ℕ, Measurable G ∧
      ∀ x y, Jump x y ↔ Isomorphic (G x) (G y) := by
  have : Infinite (Up B) := Infinite.of_injective diag diag_injective
  have : Up B ⊨ T := up_model T
  exact one_jump H.rich (H.chosen.many_of_admits complete () demand)

end IU.Ch5

#print axioms IU.Ch5.original_comparison
#print axioms IU.Ch5.replacing_classes
#print axioms IU.Ch5.replacing_classes_single
