import ExtensionRecords1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable (G : GroupCode M) {Q R f d b : M.obj}

def Flows (M : ZFCModel.{0}) (ω Q b u : M.obj) :=
  ∀ q, M.mem q Q → ∃ n, M.mem n ω ∧
    ∀ i j x y, M.mem n i → M.mem n j → M.atPair u i x → M.atPair u j y → Test M b x y q

def Ends (M : ZFCModel.{0}) (ω Q b u y : M.obj) :=
  ∀ q, M.mem q Q → ∃ n, M.mem n ω ∧
    ∀ i x, M.mem n i → M.atPair u i x → Test M b x y q

def RowClosed (M : ZFCModel.{0}) (ω Q A b : M.obj) :=
  ∀ u, M.Map u ω A → Flows M ω Q b u → ∃ y, M.mem y A ∧ Ends M ω Q b u y

theorem dClosed (M : ZFCModel.{0}) (ω Q A b : Nat) :
    M.D (fun s => RowClosed M (s ω) (s Q) (s A) (s b)) := by
  unfold RowClosed Flows Ends Test
  sets16410

theorem closed_rows (q : Fractions M Q) :
    RowClosed M M.omega Q G.carrier b ↔ SeqComplete G b := by
  have h {u} (m : M.Map u M.omega G.carrier) : Flows M M.omega Q b u ↔ CauchyRow M b u := by
    constructor
    · intro w a
      obtain ⟨n,k,l⟩ := w _ (q.has a)
      exact ⟨n,k,fun i j hi hj r s => test_iff.mp (l _ _ _ _ r s (m.2 _ hi).2 (m.2 _ hj).2)⟩
    intro w z hz
    obtain ⟨a,rfl⟩ := (q _).mp hz
    obtain ⟨n,k,l⟩ := w a
    refine ⟨n,k,fun i j x y r s v t => ?_⟩
    rw [← map_at m v,← map_at m t]
    exact test_iff.mpr (l _ _ (pair_domain m v).1 (pair_domain m t).1 r s)
  have e {u y} (m : M.Map u M.omega G.carrier) : Ends M M.omega Q b u y ↔ RowLimit M b u y := by
    constructor
    · intro w a
      obtain ⟨n,k,l⟩ := w _ (q.has a)
      exact ⟨n,k,fun i hi r => test_iff.mp (l _ _ r (m.2 _ hi).2)⟩
    intro w z hz
    obtain ⟨a,rfl⟩ := (q _).mp hz
    obtain ⟨n,k,l⟩ := w a
    refine ⟨n,k,fun i x r v => ?_⟩
    rw [← map_at m v]
    exact test_iff.mpr (l _ (pair_domain m v).1 r)
  constructor
  · intro w u m c
    obtain ⟨y,k,l⟩ := w _ m ((h m).mpr c)
    exact ⟨y,k,(e m).mp l⟩
  intro w u m c
  obtain ⟨y,k,l⟩ := w _ m ((h m).mp c)
  exact ⟨y,k,(e m).mpr l⟩

end IU1796.History
