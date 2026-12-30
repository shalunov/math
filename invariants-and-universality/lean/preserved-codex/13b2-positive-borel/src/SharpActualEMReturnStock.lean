import SharpActualEMAtOne
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 25000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}}

/-- All heights strictly between γ and k satisfying the successor
tests of the fixed rank graph. -/
def sharpEMReturnStock (V : ZFCModel.{0}) (γ k R I : V.obj) :=
  ∀ i, V.mem i I ↔ V.mem i k ∧ V.mem γ i ∧
    (∀ c, V.mem (V.succ c) i → V.mem (V.app R (V.succ c)) (V.succ i))

theorem sharp_actual_em_return_stock {γ k v R : V.obj}
    (ok : V.Ordinal k) (ov : V.Ordinal v) (kv : V.mem k v)
    (rm : V.Map R v (V.succ v)) : ∃ I, sharpEMReturnStock V γ k R I := by
  have test : sharpEMUniform (fun M s => M.mem (s 1) (s 0) ∧
      ∀ c b q u, b = M.succ c → u = M.succ (s 0) → M.mem b (s 0) →
        M.atPair (s 2) b q → M.mem q u) := by
    repeat first | apply sharpEMUniform.atom | apply sharpEMUniform.succEq
                 | apply sharpEMUniform.atPair | apply sharpEMUniform.both
                 | apply sharpEMUniform.imp | apply sharpEMUniform.every
  obtain ⟨I,cut⟩ := V.cut k (push γ (V.env R))
    (fun s => V.mem (s 1) (s 0) ∧ ∀ c b q u, b = V.succ c → u = V.succ (s 0) →
      V.mem b (s 0) → V.atPair (s 2) b q → V.mem q u) (test.asDef V)
  change ∀ i, V.mem i I ↔ V.mem i k ∧ V.mem γ i ∧
    ∀ c b q u, b = V.succ c → u = V.succ i → V.mem b i → V.atPair R b q → V.mem q u at cut
  refine ⟨I,fun i => (cut i).trans (and_congr_right fun ik => and_congr Iff.rfl ?_)⟩
  constructor
  · intro good c ci
    exact good c _ _ _ rfl rfl ci (rm.2 _ (ov.1 _ kv _ (ok.1 _ ik _ ci))).2
  · rintro good c _ q _ rfl rfl ci cq
    exact map_at rm cq ▸ good c ci

/-- Collect exactly the realized names below k, with no requirement
that their word witness pass any additional test. -/
theorem sharp_actual_em_low_names (V : ZFCModel.{0}) (A w k : V.obj) :
    ∃ Y, ∀ i, V.mem i Y ↔ sharpEMWordPoint V A w i ∧ V.mem i k := by
  obtain ⟨Y,cut⟩ := V.cut k (push A (V.env w))
    (fun s => sharpEMWordPoint V (s 1) (s 2) (s 0))
    ((sharp_actual_em_uniform_word_point 1 2 0).asDef V)
  exact ⟨Y,fun i => (cut i).trans and_comm⟩

end IU13B2.Dyadic.InternalTree.Loom
