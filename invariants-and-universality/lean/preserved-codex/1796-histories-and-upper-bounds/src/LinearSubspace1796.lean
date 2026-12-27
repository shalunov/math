import LocalNormBasis1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable (G H : GroupCode M) {Q R S f d t b v e c τ σ i : M.obj}

/-- Real-linear isomorphism onto the image. Both continuity tests use
    the original norms, with no requirement that lengths be preserved. -/
def LinearSubspace (S σ τ d e i : M.obj) :=
  Embedding G H i ∧
  (∀ a x, M.mem a S → M.mem x G.carrier →
    M.app i (joinVal M σ a x) = joinVal M τ a (M.app i x)) ∧
  (∀ x, M.mem x G.carrier → ∀ r : Radius M, ∃ q : Radius M, ∀ y, M.mem y G.carrier →
    M.mem (frac q) (M.app d (difference G x y)) →
      M.mem (frac r) (M.app e (difference H (M.app i x) (M.app i y)))) ∧
  (∀ x, M.mem x G.carrier → ∀ r : Radius M, ∃ q : Radius M, ∀ y, M.mem y G.carrier →
    M.mem (frac q) (M.app e (difference H (M.app i x) (M.app i y))) →
      M.mem (frac r) (M.app d (difference G x y)))

theorem LinearCopy.subspace (h : LinearCopy G H S σ τ d e i) : LinearSubspace G H S σ τ d e i := by
  refine ⟨h.embedding,h.scalar,fun _ hx r => ⟨r,?_⟩,fun _ hx r => ⟨r,?_⟩⟩ <;>
    intro y hy <;> rw [h.distance G H hx hy] <;> exact id

theorem linear_subspace_iff (n : LocalNorm G Q R f d t b) (m : LocalNorm H Q R f e v c) :
    LinearSubspace G H S σ τ d e i ↔ TopEmbedding G H t v i ∧
      ∀ a x, M.mem a S → M.mem x G.carrier →
        M.app i (joinVal M σ a x) = joinVal M τ a (M.app i x) := by
  constructor
  · rintro ⟨j,h,u,w⟩
    have l {x} (hx : M.mem x G.carrier) := (j.1.1.2 _ hx).1
    refine ⟨⟨j,?_,?_⟩,h⟩
    · intro V hv x hx z
      obtain ⟨r,a⟩ := m.basis H hv z
      obtain ⟨q,y⟩ := u _ hx r
      obtain ⟨U,b,k,p⟩ := n.refine G hx q
      exact ⟨U,b,k,fun v h => a _ (l (n.2.1.top.subsets _ b _ h))
        (y _ (n.2.1.top.subsets _ b _ h) (p _ h))⟩
    intro U hu x hx z
    obtain ⟨r,a⟩ := n.basis G hu z
    obtain ⟨q,y⟩ := w _ hx r
    obtain ⟨V,b,k,p⟩ := m.refine H (l hx) q
    exact ⟨V,b,k,fun v h d => a _ h (y _ h (p _ d))⟩
  rintro ⟨⟨j,u,w⟩,h⟩
  have l {x} (hx : M.mem x G.carrier) := (j.1.1.2 _ hx).1
  refine ⟨j,h,?_,?_⟩
  · intro x hx r
    obtain ⟨V,b,k,p⟩ := m.refine H (l hx) r
    obtain ⟨U,a,o,y⟩ := u _ b _ hx k
    obtain ⟨q,t⟩ := n.basis G a o
    exact ⟨q,fun z hz d => p _ (y _ (t _ hz d))⟩
  intro x hx r
  obtain ⟨U,b,k,p⟩ := n.refine G hx r
  obtain ⟨V,a,o,y⟩ := w _ b _ hx k
  obtain ⟨q,t⟩ := m.basis H a o
  exact ⟨q,fun z hz d => p _ (y _ hz (t _ (l hz) d))⟩

end IU1796.History
