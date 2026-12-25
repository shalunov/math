import NaturalModels
open FirstOrder
open scoped FirstOrder
namespace IU.Ch5

variable {L : Language.{0,0}} [Countable L.Symbols] {B I : Type} [L.Structure B] [Infinite B]
    {e : L.Formula Bool} {r : I → B}

namespace Hypotheses
variable (H : Hypotheses e r) (T : L.Theory) [B ⊨ T]

def symbol (n : ℕ) (φ : L.Formula (Fin n)) : ↥(H.signature.D (Fin n)) :=
  ⟨fun x => φ.Realize x, Set.empty_definable_iff.mpr ⟨φ,rfl⟩⟩

omit [Infinite B] in
theorem symbol_onto (n : ℕ) : Function.Surjective (H.symbol n) := by
  intro p
  obtain ⟨φ,h⟩ := Set.empty_definable_iff.mp
    (show (∅ : Set (Up B)).Definable L p.val from p.property)
  exact ⟨φ,Subtype.ext h.symm⟩

theorem read_one (q : Models H.signature ℕ) :
    ∃ m : NatModel T, ∀ n φ x, m.truth n φ x ↔ q.val n (H.symbol n φ) x := by
  obtain ⟨f,hf,hq,N,hn,hT⟩ := H.actual_model T q
  let g (i : ℕ) : N := ⟨f i, show f i ∈ (N : Set (Up B)) by rw [hn]; exact Set.mem_range_self _⟩
  have bij : Function.Bijective g := by
    constructor
    · exact fun _ _ h => hf (congrArg Subtype.val h)
    · intro x
      have hx : x.val ∈ Set.range f := hn ▸ x.property
      obtain ⟨u,hu⟩ := hx
      exact ⟨u,Subtype.ext hu⟩
  let d := (Equiv.ofBijective g bij).symm
  let := d.inducedStructure (L := L)
  let h : N ≃[L] ℕ := d.inducedStructureEquiv
  have sat : ℕ ⊨ T := (h.toElementaryEmbedding.theory_model_iff T).mp hT
  refine ⟨⟨_,sat⟩,fun n φ x => ?_⟩
  rw [← hq]
  change φ.Realize x ↔ φ.Realize (f ∘ x)
  have h₁ := h.symm.toElementaryEmbedding.map_formula φ x
  have h₂ := N.subtype.map_formula φ (g ∘ x)
  exact h₁.symm.trans h₂.symm

theorem read_models :
    ∃ G : Models H.signature ℕ → NatModel T, Measurable G ∧
    ∀ x y, Isomorphic x y ↔ NatIso (G x) (G y) := by
  choose G hG using H.read_one T
  refine ⟨G, measurable_models ?_, fun x y => ?_⟩
  · intro n φ t
    rw [show (fun x => (G x).truth n φ t) =
      (fun x => x.val n (H.symbol n φ) t) from funext fun x => propext (hG x n φ t)]
    have h : Measurable fun x : Models H.signature ℕ => x.val := measurable_subtype_coe
    exact (measurable_pi_apply t).comp
      ((measurable_pi_apply (H.symbol n φ)).comp ((measurable_pi_apply n).comp h))
  · rw [natural_iso]
    constructor
    · rintro ⟨d,hd⟩
      exact ⟨d,fun n φ t => (hG x n φ t).trans ((hd n _ t).trans (hG y n φ _).symm)⟩
    · rintro ⟨d,hd⟩
      refine ⟨d,fun n p t => ?_⟩
      obtain ⟨φ,rfl⟩ := H.symbol_onto n p
      exact (hG x n φ t).symm.trans ((hd n φ t).trans (hG y n φ _))

end Hypotheses
end IU.Ch5
#print axioms IU.Ch5.Hypotheses.read_models
