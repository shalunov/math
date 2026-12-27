import IU631Recipe
import IU631Pad

open IU823
open ZFSet (pair)
open InvariantsUniversality.Chapter6.Thinning (E0)
noncomputable section
namespace IU631
open scoped Classical
set_option maxHeartbeats 1000000
universe u v
variable {M : U} {Z : TransitiveZF M} {α : Type u} {β : Type v}
variable {A : Box Z α} {B : Box Z β} {n : ℕ}

variable {κ : Ordinal.{0}} {h : κ.toZFSet ∈ M} {b : Tag κ → ℕ} {w : U}

variable {J f : U}

/-- One application of the common sections, with no simultaneous choice of sections. -/
theorem recipeHits (hj : Ternary Z J) (hf : Criterion Z h n b f)
    {S : Set (Tag κ)} (hs : Full (K Z h) S) {A : Set (QuotM M × Tag κ)}
    (sections : ∀ a ∈ S, ∃ R, Full (Q Z) R ∧
      ∀ t ∈ S, b t = b a → ∀ u ∈ R, (u,t) ∈ A) (y : QuotM M × Tag κ) :
    ∃ t : Fin n → QuotM M × Tag κ, Function.Injective t ∧ (∀ i, t i ∈ A) ∧
      Recipe Z h b J f t y := by
  obtain ⟨x,s,good,sub,e⟩ := hf.2 S hs y.2
  obtain ⟨i,hi⟩ := firstExists good
  obtain ⟨R,hr,all⟩ := sections _ (sub (i 0))
  obtain ⟨u,iu,hu,ej⟩ := hj.2 _ hr (y.1,x)
  have pick (j : Fin n) : ∃ v, (v,s j) ∈ A := by
    obtain ⟨T,⟨g,_,_,rfl⟩,ht⟩ := sections _ (sub j)
    exact ⟨_,ht _ (sub j) rfl _ ⟨y.1,rfl⟩⟩
  choose v hv using pick
  let r := Function.extend i u v
  have same (j : Fin 3) : r (i j) = u j := hi.1.1.extend_apply u v j
  have comp : r ∘ i = u := funext same
  refine ⟨join r s,joinInj good.1 r,?_,s,r,i,good,hi,rfl,comp.symm ▸ iu,x,?_,e⟩
  · intro j
    change (r j,s j) ∈ A
    by_cases h : ∃ k, i k = j
    · obtain ⟨k,rfl⟩ := h
      rw [same]
      exact all _ (sub _) (hi.1.2 k) _ (hu k)
    · rw [show r j = v j from Function.extend_apply' u v j h]
      exact hv j
  · rw [comp]
    exact ej

/-- Both graphs are built once, including the default on invalid inputs.
The coverage conclusion here takes the actual section data for a single set. -/
theorem positiveTransfer (hb : Num (K Z h) b) (d : Tag κ)
    (hj : Ternary Z J) (hf : Criterion Z h n b f) :
    ∃ g w, MapOn M (fun t : Fin n → QuotM M × Tag κ => Function.Injective t)
        (bag (X Z h)) (X Z h).c g ∧
      MapOn M (fun t : Fin n → QuotM M × Tag κ => Function.Injective t)
        (graph (X Z h)) (X Z h).c w ∧
      ∀ (A : Set (QuotM M × Tag κ)) (S : Set (Tag κ)), Full (K Z h) S →
        (∀ a ∈ S, ∃ R, Full (Q Z) R ∧ ∀ t ∈ S, b t = b a → ∀ u ∈ R, (u,t) ∈ A) →
        ∀ y, ∃ t : Fin n → QuotM M × Tag κ, Function.Injective t ∧ (∀ i, t i ∈ A) ∧
          edge g (bag (X Z h) t) ((X Z h).c y) ∧ edge w (graph (X Z h) t) ((X Z h).c y) := by
  obtain ⟨u⟩ := qNonempty Z
  let P := X Z h
  have rd := recipeD n hb hj.1.mem hf.1.mem
  have un := fun (t : Fin n → QuotM M × Tag κ) (_ : Function.Injective t) => recipeUnique hj hf t
  have ext (t t' : Fin n → QuotM M × Tag κ) (_ : Function.Injective t)
      (_ : Function.Injective t') (e : bag P t = bag P t') (y : QuotM M × Tag κ) :
      Recipe Z h b J f t y ↔ Recipe Z h b J f t' y := by
    unfold Recipe
    rw [show bag (X Z h) t = bag (X Z h) t' from e]
  have ext' (t t' : Fin n → QuotM M × Tag κ) (_ : Function.Injective t)
      (_ : Function.Injective t') (e : graph P t = graph P t') (y : QuotM M × Tag κ) :
      Recipe Z h b J f t y ↔ Recipe Z h b J f t' y := by
    have he : t = t' := by
      funext i
      apply xi Z h
      apply (atGraph (B:=P) (f:=t) (i:=i)).mp
      rw [e]
      exact atGraph.mpr rfl
    rw [he]
  obtain ⟨g,hg,eg⟩ := totalize (R:=Recipe Z h b J f)
    (injD P (xi Z h) n) (bagV P n) (xi Z h) (u,d) rd ext un
  obtain ⟨w,hw,ew⟩ := totalize (R:=Recipe Z h b J f)
    (injD P (xi Z h) n) (V.self (vec P n)) (xi Z h) (u,d) rd ext' un
  refine ⟨g,w,hg,hw,?_⟩
  intro A S hs sec y
  obtain ⟨t,ht,sub,r⟩ := recipeHits hj hf hs sec y
  exact ⟨t,ht,sub,eg t ht y r,ew t ht y r⟩

end IU631
