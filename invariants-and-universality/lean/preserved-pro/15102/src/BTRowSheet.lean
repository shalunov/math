import BSheet
import BTLift

/-! Move a presentation to any chosen region, with zero outside. -/
namespace Blocks
universe u
variable {k : Type u} [Field k] {lie : Bool} {T : Set (Term k × Term k)} {n : ℕ}

theorem reindex_sheet {B Y L D : Type u} [AddCommGroup D] [Module k D]
    (P : Sheet k D B L) (hp : P.Good lie T n) (e : B ↪ Y) :
    ∃ R : Sheet k D Y L, R.Good lie T n ∧ R.alg = P.alg ∧ R.region = Set.range e ∧
      ∀ r (v : Fin (r+1) → B × L),
        R.entry r (fun i => (e (v i).1,(v i).2)) = P.entry r v := by
  obtain ⟨modl,gen,_,Q,π,onto,hom,ann,nil,del,ker⟩ := hp
  let f : Y × L → P.U := fun p => Function.extend e (fun b => P.g (b,p.2)) (fun _ => 0) p.1
  have read (b : B) (l : L) : f (e b,l) = P.g (b,l) := e.injective.extend_apply _ _ b
  have out (p : Y × L) (h : p.1 ∉ Set.range e) : f p = 0 :=
    Function.extend_apply' (f := e) (fun b => P.g (b,p.2)) (fun _ => 0) _ h
  have gen' : Width.AlgGenerates P.op f := by
    intro C z seed add smul mul
    apply gen C z _ add smul mul
    rintro ⟨b,l⟩
    rw [← read]
    exact seed _
  have del' : Width.BlockDeletes Q.op (π ∘ f) Prod.fst := by
    let e' : (Set.univ : Set B) ↪ Y :=
      ⟨fun b => e b.val,fun _ _ h => Subtype.ext (e.injective h)⟩
    apply deletes_of_rows del e'
    rintro ⟨y,l⟩
    by_cases hy : y ∈ Set.range e
    · obtain ⟨b,rfl⟩ := hy
      exact Or.inr ⟨⟨b,Set.mem_univ _⟩,(b,l),rfl,rfl,congrArg π (read b l)⟩
    · left
      exact (congrArg π (out (y,l) hy)).trans (map_zero π)
  let R : Sheet k D Y L := ⟨P.U, P.op, f, Set.range e, P.base⟩
  refine ⟨R,⟨modl,gen',out,Q,π,onto,hom,ann,nil,del',ker⟩,rfl,rfl,?_⟩
  intro r v
  have eq : f ∘ (fun i => (e (v i).1,(v i).2)) = P.g ∘ v :=
    funext fun i => read (v i).1 (v i).2
  exact congrArg (fun w => P.data (word P.op r w)) eq

end Blocks
