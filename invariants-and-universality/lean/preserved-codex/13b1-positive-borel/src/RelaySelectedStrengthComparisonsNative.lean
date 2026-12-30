import RelaySelectedAmbientNative
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {M : ZFCModel.{0}}

/-- Choose the original diagrams and successor before seeing a copy map.
The same choice supports every rank comparison. The ambient target and
the actual range of the copied charts are both retained. -/
theorem actual_selected_strength_comparisons {δ W H κ ℓ A b : M.obj}
    (h : Inaccessible M δ) (v : levels M δ W) (kδ : M.mem κ δ)
    (ωκ : M.mem M.omega κ) (kell : M.mem κ ℓ) (ellδ : M.mem ℓ δ)
    (sc : StrongBelow M δ H κ) (θ : M.obj) (θo : M.Ordinal θ) (δθ : M.mem δ θ)
    (ax : M.mem A (M.app W δ)) (tr : M.isTrans A) (a0 : M.mem b A) :
    ∃ R Y j I O N D P F L J Q S T C B f,
      SelectedOriginal M (M.app W δ) H κ ℓ θ A R Y j I O N D P F L J Q S T C B f ∧
      ∀ η R' p, Inaccessible M η → levels M η R' →
        Elementary M (M.app W δ) (M.app R' η) p →
        ∃ D' P' F' L' J' Q' S' U C' B' k f' c,
          SelectedMapped M (M.app R' η) κ ℓ A p I O N D P F L J Q S T B f
            D' P' F' L' J' Q' S' U C' B' k f' c ∧
          (∃ e, Elementary M U (M.app p T) e ∧ ∀ x, M.mem x U → M.app e x = x) ∧
          Elementary M T (M.app p T) k ∧ Elementary M A (M.app p T) c ∧
          Elementary M (M.app p A) U (M.app p f) ∧
          Elementary M (M.app p A) (M.app p T) (M.app p f) ∧
          (∀ x, M.mem x A → M.app c x = M.app (M.app p f) (M.app p x)) ∧
          DirectedSeedPresentation M A T (M.app p T) f c ∧
          ∀ Z m c₀, Elementary M (M.app p T) Z m →
            (∀ x, M.mem x A → M.app c₀ x = M.app m (M.app p (M.app f x))) →
            DirectedSeedPresentation M A T Z f c₀ := by
  obtain ⟨R,Y,j,I,O,N,D,P,F,L,J,Q,S,T,C,B,f,orig⟩ :=
    actual_selected_original h v kδ ωκ kell ellδ sc θ θo δθ ax tr a0
  refine ⟨R,Y,j,I,O,N,D,P,F,L,J,Q,S,T,C,B,f,orig,?_⟩
  intro η R' p h' v' pre
  have kx := v.ordinals h.1.1 (at_top _ _) _ kδ
  obtain ⟨D',P',F',L',J',Q',S',U,C',B',k,f',c,copy⟩ :=
    actual_selected_mapped h v h' v' pre ax ⟨_,a0⟩ orig kx
  exact ⟨D',P',F',L',J',Q',S',U,C',B',k,f',c,copy,
    actual_selected_ambient_lift h v h' v' pre ax ⟨_,a0⟩ orig copy⟩

end IU13B2.Dyadic.InternalTree.Loom.RankSets
