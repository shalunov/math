import RelaySeedLosProjectionNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 22000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

theorem seed_member_test {D X W a : M.obj} (wm : M.Map W D X) :
    ∃ C, SeedTest M D C (fun d => M.mem (M.app W d) a) := by
  obtain ⟨C,c⟩ := M.cut D (push W (M.env a))
    (fun p => ∃ u, M.atPair (p 1) (p 0) u ∧ M.mem u (p 2)) (by sets16410)
  change ∀ d, M.mem d C ↔ M.mem d D ∧ ∃ u, M.atPair W d u ∧ M.mem u a at c
  refine ⟨C,fun d => (c _).trans (and_congr_right fun dd => ?_)⟩
  exact ⟨fun ⟨u,du,ua⟩ => Eq.mp (congrArg (fun x => M.mem x a) (map_at wm du).symm) ua,fun ua => ⟨_,(wm.2 _ dd).2,ua⟩⟩

theorem intrinsic_seed_los_neg {n D F A T H X Y q a b c d : M.obj}
    (uf : SeedUltra M D F) (ct : codes M n T Y)
    (source : IU13B1.Large.minus M X a c) (target : IU13B1.Large.minus M Y b d)
    (los : SeedLosPair M n D F A T H X q a b) :
    SeedLosPair M n D F A T H X q c d := by
  intro s W t sm wm tm mt w
  obtain ⟨C,test⟩ := seed_member_test (a := a) wm
  have sub : ∀ i, M.mem i D → (M.mem (M.app W i) c ↔ ¬ M.mem (M.app W i) a) := by
    intro i id
    exact (source _).trans ⟨And.right,fun h => ⟨(wm.2 _ id).1,h⟩⟩
  exact ((target _).trans ⟨And.right,fun h => ⟨(ct _).mpr tm,h⟩⟩).trans
    ((not_congr (los _ _ _ sm wm tm mt w)).trans
      ((intrinsic_seed_test_neg uf test).symm.trans (seed_accepted_congr sub).symm))

theorem intrinsic_seed_los_meet {n D F A T H X q a b c d e f : M.obj}
    (uf : SeedFilter M D F) (source : IU13B1.Large.meet M a c e) (target : IU13B1.Large.meet M b d f)
    (ab : SeedLosPair M n D F A T H X q a b) (cd : SeedLosPair M n D F A T H X q c d) :
    SeedLosPair M n D F A T H X q e f := by
  intro s W t sm wm tm mt w
  obtain ⟨B,bb⟩ := seed_member_test (a := a) wm
  obtain ⟨C,cc⟩ := seed_member_test (a := c) wm
  exact (target _).trans ((and_congr (ab _ _ _ sm wm tm mt w) (cd _ _ _ sm wm tm mt w)).trans
    ((intrinsic_seed_test_meet uf bb cc).symm.trans (seed_accepted_congr fun d _ => (source _).symm)))

theorem intrinsic_seed_los_atomic {n D F A T H X Y q a b i j : M.obj} {c : Bool}
    (ca : codes M n A X) (ct : codes M n T Y)
    (stock : ∀ f, M.mem f H ↔ M.Map f D A)
    (ii : M.mem i n) (jj : M.mem j n)
    (ar : ∀ f g, M.mem f H → M.mem g H →
      (testAt M c (M.app q f) (M.app q g) ↔ modSeed M D F f g c))
    (src : atom M X a i j (c = true)) (dst : atom M Y b i j (c = true)) :
    SeedLosPair M n D F A T H X q a b := by
  intro s W t sm wm tm mt w
  have sa : ∀ d, M.mem d D →
      (M.mem (M.app W d) a ↔ testAt M c (M.app (M.app s i) d) (M.app (M.app s j) d)) := by
    intro d dd
    have rr := seed_tuple_read_at sm (fun f h => (stock f).mp h)
      ((ca _).mp (wm.2 _ dd).1) (w _ dd) dd
    have ex := src (M.app W d)
    rw [rr _ ii,rr _ jj] at ex
    cases c <;>
      simpa [testAt,(wm.2 _ dd).1] using ex
  have ta : (M.mem t b ↔ testAt M c (M.app q (M.app s i)) (M.app q (M.app s j))) := by
    have ex := dst t
    rw [mt _ ii,mt _ jj] at ex
    cases c <;> simpa [testAt,(ct _).mpr tm] using ex
  exact ta.trans ((ar _ _ (sm.2 _ ii).1 (sm.2 _ jj).1).trans
    (seed_accepted_congr sa).symm)

end IU13B2.Dyadic.InternalTree.Loom
