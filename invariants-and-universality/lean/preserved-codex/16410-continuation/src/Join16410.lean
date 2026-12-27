import InnerAleph16410
import FullProduct16410
import RealizedContrast16410
/-! §16.4.10. The first statement is unconditional given a GCH ground
and its filter. The last statement is the conditional original receiver,
with the mathematical inputs still to be supplied stated in full. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
namespace IU16410
open Construct Stage

theorem specified_ground_and_extension (V : ZFCModel.{0}) (cnt : CountableModel V)
    (g : V.GCH) (F : GenericFilter V) :
    ∃ (E : CohenExtension.{0}) (eq : V = E.ground),
      (∀ p, F.holds p ↔ E.extension.mem (E.includeGround (eq ▸ p)) E.generic) ∧
      E.relationNames ∧ E.Preserves ∧ ContinuumOmission E.extension ∧
      ¬ AbstractAtK E.extension ∧ ¬ MetrizableSINAtK E.extension ∧
      (∃ (H : GroupCode V) (t e : V.obj), BiMetric H t e ∧ WeightEq H t V.K ∧
        V.Equinum H.carrier V.K ∧
        (∀ (G : GroupCode V) (s d : V.obj), BiMetric G s d →
          ∀ k, V.mem k V.K → WeightLE G s k → Isometric G H d e) ∧
        (∀ (G : GroupCode V) (s : V.obj), MetrizableSIN G s →
          ∀ k, V.mem k V.K → WeightLE G s k → ∃ f, TopEmbedding G H s t f) ∧
        (∀ G : GroupCode V, ∀ k, V.mem k V.K → V.AtMost G.carrier k → ∃ f, Embedding G H f)) ∧
      (∃ (P : GroupCode V) (t e : V.obj), BiMetric P t e ∧
        ∀ (G : GroupCode V) (s d : V.obj), BiMetric G s d → WeightLE G s V.K →
          Isometric G P d e) := by
  obtain ⟨E,e,q,r,p,n,u,v⟩ := negative_for_specified_filter V cnt g F
  exact ⟨E,e,q,r,p,n,u,v,contains_smaller g,full_product g⟩

/-- The remaining choice input concerns constructible bijections.
The second input concerns the ranks of individual subsets, measured
by the resulting inner structure's own constructible hierarchy. -/
theorem gch_from_constructible_bounds
    (order : ∀ (M : ZFCModel.{0}) (x : Obj M),
      ∃ i : Obj M, M.Ordinal i.val ∧ equiL M x.val i.val)
    (height : ∀ (M : ZFCModel.{0}) (a b k : Obj M) (z : (inner M a b k).ZFC),
      let V : ZFCModel.{0} := ⟨inner M a b k,z⟩
      ∀ t, V.InfiniteCard t → ∀ x, V.sub x t →
        ∃ i, V.Ordinal i ∧ V.AtMost i t ∧ V.mem x (L V i))
    (h : ConZFC) : Consistent (fun V => V.GCH) := by
  obtain ⟨M⟩ := h
  obtain ⟨a,b,k,_,_,_,r⟩ := inner_fixed_ordinals M
  have z : (inner M a b k).ZFC := by
    apply r.mpr
    intro x
    obtain ⟨i,o,t⟩ := order M x
    exact ⟨i,(inner_ord _ _ _ _).mpr o,(inner_equi _ _ _ _ _).mpr t⟩
  exact ⟨⟨inner M a b k,z⟩,gch_of_height _ (height M a b k z)⟩

/-- Full target shape, still conditional. In particular the last input
is the original isometricHost field, not inferred from either of the two
different products in specified_ground_and_extension. -/
theorem fixed_result_via_L
    (order : ∀ (M : ZFCModel.{0}) (x : Obj M),
      ∃ i : Obj M, M.Ordinal i.val ∧ equiL M x.val i.val)
    (height : ∀ (M : ZFCModel.{0}) (a b k : Obj M) (z : (inner M a b k).ZFC),
      let V : ZFCModel.{0} := ⟨inner M a b k,z⟩
      ∀ t, V.InfiniteCard t → ∀ x, V.sub x t →
        ∃ i, V.Ordinal i ∧ V.AtMost i t ∧ V.mem x (L V i))
    (doucha : ∀ M : ZFCModel.{0}, M.GCH →
      ∀ k, M.InfiniteCard k → M.mem M.omega k →
        ∃ H : GroupCode M, ∃ t e, BiMetric H t e ∧ WeightEq H t k ∧
          ∀ G : GroupCode M, ∀ s d, BiMetric G s d → WeightLE G s k →
            ∃ f, Hom G H f ∧ ∀ x y, M.mem x G.carrier → M.mem y G.carrier →
              ∀ q : Radius M, q.small d x y ↔ q.small e (M.app f x) (M.app f y))
    (h : ConZFC) :
    (∃ E : CohenExtension.{0}, Contrast E) ∧ Consistent ContinuumOmission ∧
      Independent AbstractAtK ∧ Independent MetrizableSINAtK :=
  realized_contrast_16410 (gch_from_constructible_bounds order height) doucha h
end IU16410
