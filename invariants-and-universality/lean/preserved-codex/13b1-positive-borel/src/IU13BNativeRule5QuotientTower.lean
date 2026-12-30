import IU13BNativeRule5QuotientComparison

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 26000000
set_option maxRecDepth 8000

open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5
variable {V : ZFCModel.{0}}

theorem QuotientValues.constant_mem {Ambient τ α A E j P Z c x : V.obj}
    (qv : QuotientValues V Ambient τ α A E j P Z c) (xa : V.mem x A) :
    V.mem (V.app j x) Z := by
  obtain ⟨f,_,_,pp,hit⟩ := qv.constant _ xa
  rw [← map_at qv.map hit]
  exact (qv.map.2 _ pp).1

/-- Every internal arity of E is read by a constant from the very same
stock. The uncollapsed constant lives in Z, with no bound on the rank
of its value. The key, tested set, support stocks and answer are small. -/
theorem QuotientValues.tower_read
    {δ H Ambient τ α W N L Wr I E U j P Z c : V.obj}
    (qv : QuotientValues V Ambient τ α (V.app H (V.succ α)) E j P Z c)
    (d : Inaccessible V δ) (h : levels V δ H)
    (incl : V.sub (V.app H δ) Ambient)
    (ta : V.mem τ α) (ad : V.mem α δ) (ha : Inaccessible V α) (wa : levels V α W)
    (ns : ∀ n, V.mem n V.omega → SupportStock V n τ (V.app N n))
    (ls : ∀ n, V.mem n V.omega → SupportStock V n α (V.app L n))
    (nr : V.mem N (V.app H δ)) (lr : V.mem L (V.app H δ))
    (ir : V.mem I (V.app H δ)) (er : V.mem E (V.app H δ))
    (nm : V.Map N V.omega Wr) (lm : V.Map L V.omega U)
    (tower : ActualDerivedTower V N L j I E U) :
    ∀ n, V.mem n V.omega →
      V.mem (V.app N n) Ambient ∧ V.mem (V.app L n) Ambient ∧
      Scope.Support V Ambient n τ (V.app N n) ∧ Scope.Support V Ambient n α (V.app L n) ∧
      ∀ B, V.sub B (V.app N n) →
        V.mem B (V.app H (V.succ α)) ∧ V.mem B Ambient ∧ V.mem (V.ordered n B) Ambient ∧
        V.mem (V.ordered n B) I ∧ V.mem (V.app E (V.ordered n B)) Ambient ∧
        V.atPair E (V.ordered n B) (V.app E (V.ordered n B)) ∧
        V.sub (V.app E (V.ordered n B)) (V.app L n) ∧ V.mem (V.app j B) Z ∧
        Scope.ConstantValue V Ambient τ P c B (V.app j B) ∧
        ∀ z, V.mem z (V.app L n) →
          (V.mem z (V.app E (V.ordered n B)) ↔ V.mem z (V.app j B)) := by
  have tr := h.trans d.1.1 (at_top _ _)
  intro n nw
  have dn := derived_edge_mem tr nr (nm.2 _ nw).2
  have tn := derived_edge_mem tr lr (lm.2 _ nw).2
  refine ⟨incl _ dn,incl _ tn,derive_support_scope (ns _ nw),derive_support_scope (ls _ nw),?_⟩
  intro B bs
  have br := rank_subset_mem h dn bs
  have key := (tower.keys (V.ordered n B)).mpr ⟨n,B,_,nw,(nm.2 _ nw).2,bs,rfl⟩
  have hit := (tower.map.2 _ key).2
  have nα := wa.ordinals ha.1.1 (at_top _ _) _ (ha.1.1.1 _ ha.2.1 _ nw)
  have tα := wa.ordinals ha.1.1 (at_top _ _) _ ta
  have ba : V.mem B (V.app H (V.succ α)) := by
    refine (h.2 _ (below_top (inaccessible_succ_mem d ad)) _).mpr ⟨α,at_top _ _,?_⟩
    rw [h.agree wa d.1.1 (below_top ad) (at_top _ _)]
    exact fun _ xb => rank_map_mem ha wa nα tα (supportMap_iff.mp ((ns _ nw _).mp (bs _ xb)))
  refine ⟨ba,incl _ br,incl _ (tr _ ir _ key),key,incl _ (derived_edge_mem tr er hit),hit,
    fun z hz => ((tower.read _ nw B bs z).mp hz).1,qv.constant_mem ba,
    (qv.constants _ ba _).mpr rfl,?_⟩
  exact fun z zl => (tower.read _ nw B bs z).trans ⟨And.right,fun x => ⟨zl,x⟩⟩

/-- The same stock contains every critical-point constant. Its τ-row
moves past τ before collapse. -/
theorem QuotientValues.critical_rows
    {δ H Ambient τ α E j P Z c : V.obj}
    (qv : QuotientValues V Ambient τ α (V.app H (V.succ α)) E j P Z c)
    (d : Inaccessible V δ) (h : levels V δ H) (ta : V.mem τ α) (ad : V.mem α δ)
    (fix : ∀ i, V.mem i τ → V.app j i = i) (sub : V.sub α (V.app j τ)) :
    (∀ b, V.mem b τ → Scope.ConstantValue V Ambient τ P c b b) ∧
    V.mem (V.app j τ) Z ∧ Scope.ConstantValue V Ambient τ P c τ (V.app j τ) ∧
    V.mem τ (V.app j τ) := by
  have oa := (ord_mem d.1.1 ad)
  have small := h.ordinals d.1.1 (below_top (inaccessible_succ_mem d ad))
  have ka := small _ (below_top ta)
  exact ⟨fun b bk => (qv.constants _ (small _ (below_top (oa.1 _ ta _ bk))) _).mpr (fix b bk).symm,
    qv.constant_mem ka,(qv.constants _ ka _).mpr rfl,sub _ ta⟩

end IU13B1.RankClock.Rule5
