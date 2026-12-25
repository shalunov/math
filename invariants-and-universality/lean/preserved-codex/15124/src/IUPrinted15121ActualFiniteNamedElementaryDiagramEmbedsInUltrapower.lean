import Mathlib.ModelTheory.ElementaryMaps
import Mathlib.ModelTheory.Ultraproducts
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Data.Finset.Union
import Mathlib.Tactic.Choose

open Set Filter FirstOrder

namespace InvariantsUniversality.ResidualDetector

universe u v w w'
noncomputable section

variable {L : Language.{u,v}} {G : Type w} {Y : Type w'} [L.Structure G] [L.Structure Y]

/-- A true sentence of the elementary diagram, presented as the
original formula and its finite tuple of actual named parameters. -/
structure ActualTrueElementaryRequest (L : Language.{u,v}) (G : Type w) [L.Structure G] where
  n : ℕ
  formula : L.Formula (Fin n)
  a : Fin n → G
  trueAt : formula.Realize a

private theorem realize_finite_actual_named_requests [Nonempty Y]
    (h : G ≅[L] Y) (s : Finset (ActualTrueElementaryRequest L G)) :
    ∃ f : G → Y, ∀ r ∈ s, r.formula.Realize (f ∘ r.a) := by
  classical
  let p : Finset G := s.biUnion (fun r => Finset.univ.image r.a)
  let cut (r : s) (i : Fin r.val.n) : p :=
    ⟨r.val.a i,Finset.mem_biUnion.2 ⟨r.val,r.property,Finset.mem_image.2 ⟨i,Finset.mem_univ _,rfl⟩⟩⟩
  let ψ : L.Formula (Empty ⊕ p) :=
    Language.Formula.iInf (fun r : s => r.val.formula.relabel (Sum.inr ∘ cut r))
  let τ : L.Sentence := ψ.iExs p
  have hG : G ⊨ τ := by
    change Language.Formula.Realize τ (default : Empty → G)
    refine Language.Formula.realize_iExs.2 ⟨Subtype.val,Language.Formula.realize_iInf.2 ?_⟩
    intro r
    exact Language.Formula.realize_relabel.2 r.val.trueAt
  have hY : Y ⊨ τ := (Language.elementarilyEquivalent_iff.1 h τ).1 hG
  change Language.Formula.Realize τ (default : Empty → Y) at hY
  obtain ⟨y,hy⟩ := Language.Formula.realize_iExs.1 hY
  let y₀ : Y := Classical.choice ‹Nonempty Y›
  let f (x : G) := if hx : x ∈ p then y ⟨x,hx⟩ else y₀
  refine ⟨f,?_⟩
  intro r hr
  let r' : s := ⟨r,hr⟩
  have hp : r.formula.Realize (y ∘ cut r') :=
    by have h := Language.Formula.realize_iInf.1 hy r'; rw [Language.Formula.realize_relabel] at h; exact h
  have eq : f ∘ r.a = y ∘ cut r' := by
    funext i
    have hri : r.a i ∈ p := (cut r' i).property
    exact dite_eq_left hri
  rwa [eq]

/-- The original elementary-diagram proof of ultrapower embedding.
The index set is the actual collection of assignments G → Y. This
keeps the power in the universe of the carriers, not that of the language. -/
theorem actual_elementary_diagram_embeds_in_ultrapower [Nonempty Y]
    (h : G ≅[L] Y) :
    ∃ U : Ultrafilter (G → Y), Nonempty (G ↪ₑ[L] ((U : Filter (G → Y)).Product (fun _ => Y))) := by
  classical
  let fits (r : ActualTrueElementaryRequest L G) : Set (G → Y) :=
    {f | r.formula.Realize (f ∘ r.a)}
  obtain ⟨U,hU⟩ := Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty (Set.range fits)
    (fun T ht => by
      have hReq (s : T) : ∃ r, fits r = s.val := ht s.property
      choose q hq using hReq
      obtain ⟨f,hf⟩ := realize_finite_actual_named_requests h (Finset.univ.image q)
      refine ⟨f,Set.mem_sInter.2 (fun s hs => ?_)⟩
      let s' : T := ⟨s,hs⟩
      have hMem : q s' ∈ Finset.univ.image q :=
        Finset.mem_image.2 ⟨s',Finset.mem_univ _,rfl⟩
      exact (show f ∈ s'.val from (hq s') ▸ (show f ∈ fits (q s') from hf (q s') hMem)))
  let P := (U : Filter (G → Y)).Product (fun _ => Y)
  let e (x : G) : P := (fun f : G → Y => f x : P)
  have read {n : ℕ} (φ : L.Formula (Fin n)) (a : Fin n → G) :
      φ.Realize a → φ.Realize (e ∘ a) := by
    intro ha
    let r : ActualTrueElementaryRequest L G := ⟨n,φ,a,ha⟩
    exact (Language.Ultraproduct.realize_formula_cast (u := U) φ
      (fun i (f : G → Y) => f (a i))).2 (hU ⟨r,rfl⟩)
  exact ⟨U,⟨⟨e,fun _ φ a => ⟨fun ht => by
    by_contra hFalse
    exact (Language.Formula.realize_not.1 (read φ.not a
      (Language.Formula.realize_not.2 hFalse))) ht,read φ a⟩⟩⟩⟩

end
end InvariantsUniversality.ResidualDetector

#print axioms InvariantsUniversality.ResidualDetector.actual_elementary_diagram_embeds_in_ultrapower
