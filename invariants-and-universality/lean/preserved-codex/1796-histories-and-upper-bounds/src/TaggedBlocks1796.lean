import PositiveCutStage1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {A B C L K P H : M.obj}

theorem tag_move (x : Tagged M A B L) (y : Tagged M L C P)
    (z : Tagged M A C K) (t : Tagged M K B H) : M.AtMost P H := by
  obtain ⟨_,p⟩ := M.relate P H (push M.empty (M.env M.one))
    (fun s => (∃ a u, u = M.ordered (s 2) a ∧ s 0 = M.ordered (s 2) u ∧ s 1 = s 0) ∨
      (∃ a u, u = M.ordered (s 3) a ∧ s 0 = M.ordered (s 2) u ∧ s 1 = u) ∨
      (∃ a, s 0 = M.ordered (s 3) a ∧ s 1 = M.ordered (s 2) (s 0))) (by sets16410)
  change M.Rel P H _ (fun a b => (∃ i u, u = M.ordered M.empty i ∧
    a = M.ordered M.empty u ∧ b = a) ∨ (∃ i u, u = M.ordered M.one i ∧
    a = M.ordered M.empty u ∧ b = u) ∨ ∃ i, a = M.ordered M.one i ∧ b = M.ordered M.empty a) at p
  apply disjoint_codes p
  · intro v hv
    rcases (y _).mp hv with ⟨u,hu,rfl⟩|⟨c,hc,rfl⟩
    · rcases (x _).mp hu with ⟨a,ha,rfl⟩|⟨b,hb,rfl⟩
      · exact ⟨_,(t _).mpr (.inl ⟨_,(z _).mpr (.inl ⟨a,ha,rfl⟩),rfl⟩),
          .inl ⟨_,_,rfl,rfl,rfl⟩⟩
      · exact ⟨_,(t _).mpr (.inr ⟨b,hb,rfl⟩),.inr (.inl ⟨_,_,rfl,rfl,rfl⟩)⟩
    · exact ⟨_,(t _).mpr (.inl ⟨_,(z _).mpr (.inr ⟨c,hc,rfl⟩),rfl⟩),
        .inr (.inr ⟨c,rfl,rfl⟩)⟩
  · intro a b c _ _ _ q r
    rcases q with ⟨u,_,rfl,rfl,e⟩|⟨u,_,rfl,rfl,e⟩|⟨u,rfl,e⟩ <;>
      rcases r with ⟨v,_,rfl,rfl,d⟩|⟨v,_,rfl,rfl,d⟩|⟨v,rfl,d⟩ <;>
      have h := ordered_inj (e.symm.trans d)
    · exact e.symm.trans d
    · exact (M.succ_ne _ h.1.symm).elim
    · exact (M.succ_ne _ (ordered_inj h.2).1.symm).elim
    · exact (M.succ_ne _ h.1).elim
    · rw [h.2]
    · exact (M.succ_ne _ h.1).elim
    · exact (M.succ_ne _ (ordered_inj h.2).1).elim
    · exact (M.succ_ne _ h.1.symm).elim
    · exact h.2

theorem block_finite (a : FiniteSet M A) (b : FiniteSet M B) (p : M.Product A B P) :
    FiniteSet M P := by
  obtain ⟨n,h,e⟩ := a
  obtain ⟨m,k,g⟩ := b
  obtain ⟨_,d⟩ := M.cartesian n m
  obtain ⟨i,l,q⟩ := finite_radius_product h k d
  exact ⟨i,l,equinum_transitive (product_equinum p d e g) q⟩

end IU1796.History
