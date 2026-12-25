import Test512

/-! Independent-Classes.tex 120–123, 130–133.
If the representatives are initially given in separate models, their
complete unary types can be read together in the ambient extension.
In particular all tests invariant on E-classes are preserved. -/

open FirstOrder
open scoped FirstOrder

namespace IU.Ch5

theorem one_realization {L : Language.{0,0}} [Countable L.Symbols]
    {T : L.Theory} (complete : T.IsComplete) {B : Type} [L.Structure B]
    [Infinite B] [B ⊨ T] (e : L.Formula Bool)
    (he : Equivalence (relation (M := Up B) e))
    (N : ℕ → T.ModelType.{0,0,0}) (x : ∀ i, N i) :
    ∃ r : ℕ → Up B, ∀ i (φ : L.Formula Unit),
      φ.Realize (fun _ => x i) ↔ φ.Realize (fun _ => r i) := by
  have : Up B ⊨ T := up_model T
  have H : Hypotheses e (Empty.elim : Empty → B) :=
    ⟨he,fun {i _} _ => i.elim,fun i => i.elim,fun i => i.elim⟩
  let K := ℕ × L.Formula Unit
  let P (k : K) (w : Option Unit → Up B) :=
    k.2.Realize (fun _ => x k.1) ↔ k.2.Realize (w ∘ some)
  have definable (k : K) : P k ∈ H.signature.D (Option Unit) := by
    have d : (fun w : Option Unit → Up B => k.2.Realize (w ∘ some)) ∈
        H.signature.D (Option Unit) :=
      H.signature.pull (P := fun u => k.2.Realize u)
        (Set.empty_definable_iff.mpr ⟨k.2,rfl⟩) some
    by_cases h : k.2.Realize (fun _ => x k.1)
    · simpa only [P,h,true_iff] using d
    · simpa only [P,h,false_iff] using H.signature.neg d
  have finite (s : Finset K) :
      ∃ v : ℕ → Up B, ∀ k ∈ s, P k (plug (Classical.arbitrary (Up B)) (fun _ => v k.1)) := by
    choose y hy using fun i => transfer_tests
      (complete.models_elementarily_equivalent (N i) (Up B))
      (fun k : ↥s => k.val.2) (fun _ => x i)
    refine ⟨fun i => y i (),fun k hk => ?_⟩
    change _ ↔ k.2.Realize (fun _ : Unit => y k.1 ())
    rw [show (fun _ : Unit => y k.1 ()) = y k.1 from funext fun u => by cases u; rfl]
    exact hy k.1 ⟨k,hk⟩
  obtain ⟨r,hr⟩ := H.rich (Classical.arbitrary (Up B)) K (fun _ => Unit) P
    (fun k _ => k.1) definable finite
  exact ⟨r,fun i φ => hr (i,φ)⟩

#print axioms one_realization
end IU.Ch5
