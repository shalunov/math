module
public import KunenBorelShiftForwardExact

@[expose] public section
namespace InvariantsUniversality.KunenBorel
open scoped Classical Cardinal
noncomputable section

abbrev Tagged (A : Type) := (A ⊕ A) ⊕ Bool

def taggedOperation {A : Type} (S : Set (A×A)) : Tagged A × Tagged A → Tagged A
  | (.inl (.inl x),.inl (.inr y)) => .inr (decide ((x,y)∈S))
  | _ => .inr false

theorem tagged_cardinality (A : Type) (ha : ℵ₀ ≤ Cardinal.mk A) :
    Cardinal.mk (Tagged A) ≤ Cardinal.mk A := by
  rw [Cardinal.mk_sum,Cardinal.mk_sum,Cardinal.mk_bool]
  simp only [Cardinal.lift_id]
  rw [Cardinal.add_eq_self ha]
  exact (add_le_add (le_refl _) ((Cardinal.natCast_lt_aleph0 (n:=2)).le.trans ha)).trans_eq
    (Cardinal.add_eq_self ha)

theorem shift_kunen_reverse (A : Type) (ha : ℵ₀ ≤ Cardinal.mk A) (f : Cantor×Cantor → Cantor)
    (hm : Measurable f) (hf : BorelOperationUniversal A f) : Kunen A := by
  intro S
  obtain ⟨e,he⟩ := hf (Tagged A) (tagged_cardinality A ha) (taggedOperation S)
  let R := f ⁻¹' {e (.inr true)}
  apply rect_pullback (hm (measurableSet_singleton (e (.inr true))))
  refine ⟨fun x => e (.inl (.inl x)),fun y => e (.inl (.inr y)),fun x y => ?_⟩
  change f (e (.inl (.inl x)),e (.inl (.inr y))) = e (.inr true) ↔ (x,y) ∈ S
  rw [he,e.injective.eq_iff]
  change (Sum.inr (decide ((x,y)∈S)) : Tagged A) = Sum.inr true ↔ (x,y)∈S
  simp

/-- Corollary 16.2.2 (uni:shift), with the cardinal indexed by its carrier.
    The copy of the Cantor space and the operation are actual measurable objects. -/
theorem borel_operation_with_universal_subalgebras (A : Type)
    (ha : ℵ₀ ≤ Cardinal.mk A) (hAc : Cardinal.mk A ≤ Cardinal.continuum) :
    Kunen A ↔ ∃ f : Cantor×Cantor → Cantor, Measurable f ∧ BorelOperationUniversal A f :=
  ⟨shift_kunen_forward A hAc,fun ⟨f,hm,hf⟩ => shift_kunen_reverse A ha f hm hf⟩

/-- A single separately labeled Borel test suffices, in particular for a
    Borel Sierpiński universal function on the full Cantor square. -/
theorem borel_binary_decoder_implies_universal_subalgebras (R : Set (Cantor×Cantor))
    (hm : MeasurableSet R) (h : Decoder Cantor R) :
    ∃ f : Cantor×Cantor → Cantor, Measurable f ∧ BorelOperationUniversal Cantor f :=
  shift_kunen_forward Cantor cantor_cardinal.le (decoder_gives_kunen hm h)

theorem borel_sierpinski_implies_universal_subalgebras (F : Cantor×Cantor → Cantor)
    (hF : Measurable F) (h : ∀ g : Cantor×Cantor → Cantor, ∃ p q : Cantor → Cantor,
      ∀ x y, F (p x,q y) = g (x,y)) :
    ∃ f : Cantor×Cantor → Cantor, Measurable f ∧ BorelOperationUniversal Cantor f := by
  let R := {z : Cantor×Cantor | F z 0 = true}
  have hm : MeasurableSet R := by
    change MeasurableSet ((fun z => F z 0) ⁻¹' {true})
    exact ((measurable_pi_apply 0).comp hF) (measurableSet_singleton true)
  apply borel_binary_decoder_implies_universal_subalgebras R hm
  intro S
  obtain ⟨p,q,hp⟩ := h (fun z _ => decide (z∈S))
  refine ⟨p,q,fun x y => ?_⟩
  change F (p x,q y) 0 = true ↔ _
  rw [hp]
  exact ⟨of_decide_eq_true,decide_eq_true⟩

end
end InvariantsUniversality.KunenBorel
#print axioms InvariantsUniversality.KunenBorel.borel_operation_with_universal_subalgebras
#print axioms InvariantsUniversality.KunenBorel.borel_binary_decoder_implies_universal_subalgebras
#print axioms InvariantsUniversality.KunenBorel.borel_sierpinski_implies_universal_subalgebras
