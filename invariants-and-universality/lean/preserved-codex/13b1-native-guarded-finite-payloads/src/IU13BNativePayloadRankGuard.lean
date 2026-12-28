import IU13BNativePayloadArcs

namespace IU13B1.RankClock
open IU16410 IU16410.ZFCModel
variable {M : ZFCModel.{0}} {E X F G n κ f d : M.obj}

/-- Guard the model-coded finite ranks against the actual encoded
    child-edge relation, with the tree's presence bits on the same slots. -/
def LocalRankGuard (M : ZFCModel.{0}) (n X E f : M.obj) :=
  ∀ i j a b, M.mem i n → M.mem j n → M.mem i X → M.mem j X →
    M.atPair E i j → M.atPair f i a → M.atPair f j b → M.mem b a

theorem native_rank_guard_def (M : ZFCModel.{0}) (n X E f : Nat) :
    M.D (fun t => LocalRankGuard M (t n) (t X) (t E) (t f)) := by
  unfold LocalRankGuard
  int16410

theorem native_rank_guard_cut (M : ZFCModel.{0}) (F n X E : M.obj) :
    ∃ G, ∀ f, M.mem f G ↔ M.mem f F ∧ LocalRankGuard M n X E f := by
  exact M.cut F (push n (push X (M.env E)))
    (fun t => LocalRankGuard M (t 1) (t 2) (t 3) (t 0)) (native_rank_guard_def M 1 2 3 0)

theorem native_rank_from_clock_guards
    (fm : M.Map f F κ)
    (visible : ∀ i j, M.mem i F → M.mem j F →
      ∃ n, M.mem n M.omega ∧ M.mem i (M.app d n) ∧ M.mem j (M.app d n))
    (check : ∀ n, M.mem n M.omega → ∃ g, M.Map g (M.app d n) κ ∧ M.sub g f ∧
      LocalRankGuard M (M.app d n) X E g) :
    ∀ i j, M.mem i F → M.mem j F → M.mem i X → M.mem j X →
      M.atPair E i j → M.mem (M.app f j) (M.app f i) := by
  intro i j fi fj xi xj edge
  obtain ⟨n,hn,ni,nj⟩ := visible i j fi fj
  obtain ⟨g,gm,sub,guard⟩ := check n hn
  have gi := (gm.2 _ ni).2
  have gj := (gm.2 _ nj).2
  rw [map_at fm (sub _ gi), map_at fm (sub _ gj)]
  exact guard _ _ _ _ ni nj xi xj edge gi gj

end IU13B1.RankClock
