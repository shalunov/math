import IU1712Witnessed
/-!
Invariants and Universality, §17.1.2, uni:val:B.
Boundary-of-Universality.tex at 6fcbf322f7427c66d562949b1380a8b2cf5c36c9,
lines 3844–3861, 3925–3933, 5267–5384.

The orders are constructed for any supplied transitive GCH ground.
The conclusion holds at arbitrary genuine filters on these orders.
Existence of such filters in the ambient universe is proved for every
externally countable ground. The singular index, its strict size bound,
the spectrum and the minima are all internal.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 4500000
noncomputable section
universe u
namespace IU1712.Pairing
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
open MixedBV.Ground.Relative.Native Signed Fusion Uniform Indices
variable {M a L : ZFSet.{u}}

/-- The two full products use the same internally constructed gapped scale.
Products includes generic existence through any two conditions for countable
grounds. Witnesses gives the specialization of the witnessed producer itself. -/
theorem uni_val_B (B : GroundZF M)
    (down : ∀ {x y : ZFSet.{u}}, y ∈ M → x ∈ y → x ∈ M)
    (z : Collect.CollectionZF M) (ac : Indexing M) (gch : GCH M) (t : Target M a L) :
    ∃ D ∈ L, ∃ h : Hyp M D L, ∃ V, ∃ b : V ∈ M,
      Scale M D L V ∧ Products B h b a ∧ (Countable ↥M → Witnesses B h b a) := by
  obtain ⟨D,dl,h,V,b,scale⟩ := pick_scale B down ac gch t
  refine ⟨D,dl,h,V,b,scale,orders_and_filters B down z ac t h b scale,?_⟩
  intro ct
  exact witnessed_pair B down z ac t h b scale

/-- The existential reading with both proper ordinary extensions in hand.
The quantifiers bind actual internal orders and actual generic filters. -/
theorem uni_val_B_extensions (B : GroundZF M)
    (down : ∀ {x y : ZFSet.{u}}, y ∈ M → x ∈ y → x ∈ M)
    (z : Collect.CollectionZF M) (ac : Indexing M) (gch : GCH M) (t : Target M a L)
    [Countable ↥M] :
    ∃ D ∈ L, ∃ h : Hyp M D L, ∃ V, ∃ b : V ∈ M, Scale M D L V ∧
    ∃ T E O, Digits O ∧ ∃ J₀ J₁, ∃ l : Table M D L V ∅ T E J₀, ∃ r : Table M D L V D T E J₁,
    ∃ P Q : InternalForcing M, DenseDisplay B h.index b l.selected.1 P ∧
      DenseDisplay B h.index b r.selected.1 Q ∧
      ∃ G : Set P.Conditions, ∃ H : Set Q.Conditions,
        Generic P G ∧ Generic Q H ∧ Result B h b l r a O P Q G H := by
  obtain ⟨D,dl,h,V,b,scale,_,u⟩ := uni_val_B B down z ac gch t
  obtain ⟨T,E,O,o,J₀,J₁,l,r,P,Q,p,q,G,H,w⟩ := u inferInstance
  exact ⟨D,dl,h,V,b,scale,T,E,O,o,J₀,J₁,l,r,P,Q,p,q,G,H,w.1.1,w.2.1.1,w⟩

end IU1712.Pairing
end
