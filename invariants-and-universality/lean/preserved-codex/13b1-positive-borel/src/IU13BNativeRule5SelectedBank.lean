import IU13BNativeRule5TokenStock
import IU13BNativeRule5SameHistory
import IU13BNativeScopedPrefixRank

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000

open IU16410 IU16410.ZFCModel
namespace IU13B1.RankClock.Rule5
variable {V : ZFCModel.{0}}

/-- Cut the actual signed row at the new full arity. Every registered
test at the predecessor arity remains registered on the resulting
packet. Domain, arity, payload and language are read from the same u. -/
theorem selected_bank_token
    {Region δ Codes F Tokens Dom Arity Payload Lang Languages B τ q S h : V.obj}
    (stock : ∀ d a b, V.mem d δ → V.mem a V.omega → V.sub b Codes → V.mem (token V d a b) Region →
      V.mem (token V d a b) Tokens ∧ V.atPair Dom (token V d a b) d ∧
      V.atPair Arity (token V d a b) (V.succ a) ∧ V.atPair Payload (token V d a b) b)
    (pm : V.Map Payload Tokens (V.power Codes)) (lm : V.Map Lang Tokens (V.power Codes))
    (langs : ∀ u d a, V.mem u Tokens → V.atPair Dom u d → V.atPair Arity u a →
      ∀ p, V.mem p (V.app Lang u) ↔ V.mem p (V.app Languages d) ∧ Rule5FreeInPrefix V F p a)
    (bm : V.Map B δ (V.power Codes)) (td : V.mem τ δ) (qw : V.mem q V.omega)
    (truth : ∀ p, V.mem p (V.app B τ) ↔ V.mem p (V.app Languages τ) ∧ V.atPair S p h)
    (bound : ∀ b, V.sub b (V.app B τ) → V.mem (token V τ q b) Region) :
    ∃ u, V.mem u Tokens ∧ V.atPair Dom u τ ∧ V.atPair Arity u (V.succ q) ∧
      V.atPair Lang u (V.app Lang u) ∧
      u = token V τ q (V.app Payload u) ∧
      (∀ p, V.mem p (V.app Payload u) ↔ V.mem p (V.app B τ) ∧ Rule5FreeInPrefix V F p (V.succ q)) ∧
      (∀ p, V.mem p (V.app Payload u) ↔ V.mem p (V.app Lang u) ∧ V.atPair S p h) ∧
      ∀ R, Rule5RegisteredTest V F q (V.app Languages τ) S h R →
        Rule5RegisteredTest V F q (V.app Lang u) S h R := by
  obtain ⟨b,cut⟩ := V.cut (V.app B τ) (push F (V.env (V.succ q)))
    (fun s => ∀ i, V.atPair (s 1) (s 0) i → V.mem i (s 2)) (by sets16410)
  change ∀ p, V.mem p b ↔ V.mem p (V.app B τ) ∧ Rule5FreeInPrefix V F p (V.succ q) at cut
  have sb : V.sub b (V.app B τ) := fun p pb => ((cut p).mp pb).1
  have bc : V.sub b Codes := fun p pb =>
    (V.laws.power_spec _ _).mp (bm.2 _ td).1 p (sb _ pb)
  obtain ⟨ut,ud,ua,ub⟩ := stock _ _ _ td qw bc (bound b sb)
  have row := langs _ _ _ ut ud ua
  have be := map_at pm ub
  obtain ⟨L,lc,bt⟩ := rule5_selected_dcp_truth truth cut
  have eq := V.laws.ext _ _ (fun p => (lc p).trans (row p).symm)
  refine ⟨_,ut,ud,ua,(lm.2 _ ut).2,?_,?_,?_,?_⟩
  · rw [be]
  · rw [be]
    exact cut
  · rw [be,← eq]
    exact bt
  · rintro R ⟨p,r,pc,pf,ps⟩
    exact ⟨p,r,(row p).mpr ⟨pc,fun j hj => (V.mem_succ _ _).mpr (.inl (pf j hj))⟩,pf,ps⟩

end IU13B1.RankClock.Rule5
