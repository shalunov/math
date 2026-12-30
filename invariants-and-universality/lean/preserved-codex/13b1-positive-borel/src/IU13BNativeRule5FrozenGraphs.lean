import IU13BNativeRule5FrozenIteration

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 50000000
set_option maxRecDepth 8000

open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5.Scope
variable {V : ZFCModel.{0}}

open HistoryMark
/- Packet-rank projection and the atomic evaluation relation from the
custody FrozenPacket and FrozenGlobalBank modules. The lift, quantifier
mask and body edges use SharpParsedSyntax, SharpAtomicGraph and
SharpQuantifierGraph at e6547f07c0a1db313632dc46dc61242e8cc46272. -/
/-- Actual rank of a formula packet (raw authentic code, immutable
name environment) is exactly its code's original rank. -/
theorem frozen_packet_rank {Codes Names P K : V.obj}
    (packet : V.Product Codes Names P) (rk : V.Map K Codes V.omega) :
    ∃ Q, V.Map Q P V.omega ∧
      ∀ c a, V.mem c Codes → V.mem a Names → V.app Q (V.ordered c a) = V.app K c := by
  obtain ⟨Q,q⟩ := V.relate P V.omega (V.env K) (fun s =>
    ∃ c a, s 0 = V.ordered c a ∧ V.atPair (s 2) c (s 1)) (by sets16410)
  change V.Rel P V.omega Q (fun p r => ∃ c a, p = V.ordered c a ∧ V.atPair K c r) at q
  obtain ⟨m,b⟩ := q.map (by
    intro p hp
    obtain ⟨c,a,hc,ha,rfl⟩ := (packet _).mp hp
    refine ⟨V.app K c,(rk.2 c hc).1,⟨c,a,rfl,(rk.2 c hc).2⟩,?_⟩
    rintro x _ ⟨c',a',e,edge⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
    exact (map_at rk edge).symm)
  refine ⟨Q,m,?_⟩
  intro c a hc ha
  obtain ⟨c',a',e,h⟩ := b _ ((packet _).mpr ⟨c,a,hc,ha,rfl⟩)
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
  exact (map_at rk h).symm

theorem frozen_global_packet_atoms (V : ZFCModel.{0})
    (D EL ER ML MR Mk Par Var Global : V.obj) :
    ∃ A, ∀ p, V.mem p A ↔ V.mem p D ∧
      ∃ c name g, p = V.ordered (V.ordered c name) g ∧
        globalFrozenAtomic V EL ER ML MR Mk Par Var Global name c g := by
  obtain ⟨A,a⟩ := V.cut D
    (push EL (push ER (push ML (push MR (push Mk (push Par (push Var (V.env Global))))))))
    (fun s => ∃ c name g k, k = V.ordered c name ∧ s 0 = V.ordered k g ∧
      globalFrozenAtomic V (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) name c g)
    (by unfold globalFrozenAtomic frozenNameUnion frozenAtomic frozenRead; sets16410)
  refine ⟨A,fun p => (a p).trans (and_congr_right (fun _ => ?_))⟩
  constructor
  · rintro ⟨c,name,g,_,rfl,eq,t⟩
    exact ⟨c,name,g,eq,t⟩
  · rintro ⟨c,name,g,eq,t⟩
    exact ⟨c,name,g,_,rfl,eq,t⟩

/-- Produce a bounded actual internal child relation. -/
theorem sharp_bounded_lift (D F : V.obj) :
    ∃ L, V.Rel D D L (fun p q => ∃ c c' e,
      p = V.ordered c e ∧ q = V.ordered c' e ∧ V.atPair F c c') := by
  obtain ⟨L,hL⟩ := V.relate D D (V.env F)
    (fun s => ∃ c c' e, s 0 = V.ordered c e ∧ s 1 = V.ordered c' e ∧ V.atPair (s 2) c c')
    (by int16410)
  exact ⟨L,hL⟩

theorem sharp_rel_bound {D L : V.obj} {P : V.obj → V.obj → Prop}
    (rel : V.Rel D D L P) (p q : V.obj) (e : V.atPair L p q) :
    V.mem p D ∧ V.mem q D := by
  obtain ⟨a,b,ha,hb,eq⟩ := rel.1 _ e
  obtain ⟨rp,rq⟩ := ordered_inj (M := V) eq
  exact ⟨rp.symm ▸ ha,rq.symm ▸ hb⟩

theorem sharp_quantifier_mask (V : ZFCModel.{0}) (D F : V.obj) :
    ∃ Q, ∀ p, V.mem p Q ↔ V.mem p D ∧
      (∃ c g b, p = V.ordered c g ∧ V.atPair F c b) := by
  obtain ⟨Q,hQ⟩ := V.cut D (V.env F)
    (fun s => ∃ c g b, s 0 = V.ordered c g ∧ V.atPair (s 1) c b)
    (by int16410)
  exact ⟨Q,hQ⟩

/-- The quantifier graph contains precisely the in-domain pairs
that preserve the syntax packet and push a value into the assignment. -/
theorem frozen_body_graph (D F U : V.obj) :
    ∃ H, V.Rel D D H (fun p q => ∃ c b e t x, p = V.ordered c e ∧
      q = V.ordered b t ∧ V.atPair F c b ∧ V.mem x U ∧ sharpAssignmentPush V e t x) := by
  obtain ⟨H,hH⟩ := V.relate D D (push F (push U (push V.empty (V.env V.omega))))
    (fun s => ∃ c c' e t x, s 0 = V.ordered c e ∧ s 1 = V.ordered c' t ∧
      V.atPair (s 2) c c' ∧ V.mem x (s 3) ∧ V.atPair t (s 4) x ∧
      ∀ n m y, V.mem n (s 5) → m = V.succ n → V.atPair e n y → V.atPair t m y)
    (by sets16410)
  exact ⟨H,hH⟩

end IU13B1.RankClock.Rule5.Scope
