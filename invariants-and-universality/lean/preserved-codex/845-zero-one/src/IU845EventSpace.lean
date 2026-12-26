import IU845ADLink
import IU844Push
import IU844CompactCode
namespace IU844
universe u
variable {M : Type u} [L.Structure M] {w c f D : M}
set_option maxRecDepth 6200
set_option maxHeartbeats 4200000

theorem FO.sigma845 (w c : M) : Internal₁ (SigmaAlgebra w c) := by
  intro α X hx
  unfold SigmaAlgebra Sub Diff SeqUnion
  repeat' first | apply FO.maps | in_step

theorem Join845.domain (zf : ZF M) (w c : M) : ∃ B, Borel w c B := by
  obtain ⟨U,hu⟩ := zf.power c
  let P (A : M) := ∀ E, SigmaAlgebra w c E → (∀ X, OpenSet w c X → X ∈ᵐ E) → A ∈ᵐ E
  obtain ⟨B,e⟩ := zf.sep P U (by
    unfold P
    repeat' first | apply FO.sigma845 | apply FO.openSet | in_step)
  have eq (A : M) : A ∈ᵐ B ↔ Sub A c ∧ P A := (e A).trans (and_congr_left fun _ => hu A)
  have sub : ∀ A, A ∈ᵐ B → Sub A c := fun _ h => ((eq _).mp h).1
  have least : ∀ E, SigmaAlgebra w c E → (∀ A, OpenSet w c A → A ∈ᵐ E) → Sub B E :=
    fun E se oe A h => ((eq A).mp h).2 E se oe
  refine ⟨B,⟨(eq _).mpr ⟨Sub.refl _,fun _ h _ => h.1⟩,sub,?_,?_⟩,
    fun A ha => (eq A).mpr ⟨ha.1,fun _ _ op => op A ha⟩,least⟩
  · intro A ha
    obtain ⟨S,d⟩ := zf.diff c A
    refine ⟨S,d,(eq _).mpr ⟨fun i h => ((d i).mp h).1,?_⟩⟩
    intro E se oe
    obtain ⟨T,t,te⟩ := se.2.2.1 A (least E se oe A ha)
    exact zf.ext T S (fun i => (t i).trans (d i).symm) ▸ te
  · intro f mf
    obtain ⟨S,h⟩ := zf.sep (fun x => ∃ i A, i ∈ᵐ w ∧ App f i A ∧ x ∈ᵐ A) c (by inside)
    have un : SeqUnion w f S := by
      intro x
      refine (h x).trans ⟨And.right,fun k => ⟨?_,k⟩⟩
      obtain ⟨i,A,iw,ia,xa⟩ := k
      exact sub A (mf.2 i A iw ia) x xa
    refine ⟨S,un,(eq _).mpr ⟨fun x k => ((h x).mp k).1,?_⟩⟩
    intro E se oe
    obtain ⟨T,t,te⟩ := se.2.2.2 f (mf.widen (least E se oe))
    exact zf.ext T S (fun i => (t i).trans (un i).symm) ▸ te
end IU844
