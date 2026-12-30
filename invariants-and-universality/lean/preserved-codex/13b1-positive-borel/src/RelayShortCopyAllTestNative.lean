import RelayAttemptDichotomyNative
import RelayShortExtenderCopyTestsNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
open IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {M : ZFCModel.{0}}

theorem actual_short_copy_any_low_test
    {X X' Y Y' p q E D Z t a : M.obj}
    (pre : Elementary M X X' p) (issuer : Elementary M Y Y' q)
    (xt : M.isTrans X) (yt : M.isTrans Y) (yt' : M.isTrans Y')
    (ex : M.mem E Y) (dy : M.mem (M.power D) Y) (zy : M.mem Z Y)
    (dx : M.mem (M.power D) X) (ay : M.mem a Y)
    (mapE : M.Map E (M.power D) Z)
    (test : M.sub t D)
    (agree : ∀ r, M.mem r X → M.mem r Y → M.sub r D → M.app p r = M.app q r) :
    M.mem a (M.app E t) ↔ M.mem (M.app q a) (M.app (M.app q E) (M.app p t)) := by
  let _ := pre
  have tD := (M.laws.power_spec _ _).mpr test
  have ty := yt _ dy _ tD
  have tx := xt _ dx _ tD
  have uy := yt _ zy _ (mapE.2 _ tD).1
  have image := elementary_literal_map_image issuer yt yt' dy zy ex mapE
  have t' := (issuer.transfer3 (graphIn_adm M 0 1 2 (by decide) (by decide) (by decide))
    ex ty uy).mp ((graphIn_iff yt ex ty uy).mpr (mapE.2 _ tD).2)
  have rr := (graphIn_iff yt' (issuer.1.2 _ ex).1 (issuer.1.2 _ ty).1
    (issuer.1.2 _ uy).1).mp t'
  rw [agree _ tx ty test,map_at image rr]
  exact (issuer.mem_iff ay uy).symm

/-- Transport of every coded finite-arity witness test. The predecessor
moves the actual test object while the issuer moves the support and
measure table. The test need not be atomic or a two-coordinate test. -/
theorem actual_short_copy_all_arity_tests
    {X X' Y Y' p q N Z E DB Spec : M.obj}
    (pre : Elementary M X X' p) (issuer : Elementary M Y Y' q)
    (xt : M.isTrans X) (yt : M.isTrans Y) (yt' : M.isTrans Y')
    (roster : M.Map N M.omega DB) (tables : M.Map E M.omega Spec)
    (bounds : ∀ n, M.mem n M.omega →
      M.mem (M.power (M.app N n)) X ∧ M.mem (M.power (M.app N n)) Y ∧
      M.mem (M.app E n) Y ∧ M.mem Z Y ∧ M.Map (M.app E n) (M.power (M.app N n)) Z)
    (agree : ∀ n, M.mem n M.omega → ∀ r, M.mem r X → M.mem r Y →
      M.sub r (M.app N n) → M.app p r = M.app q r) :
    ∀ n, M.mem n M.omega → ∀ t s, M.sub t (M.app N n) → M.mem s Y →
      (M.mem s (M.app (M.app E n) t) ↔
        M.mem (M.app q s) (M.app (M.app q (M.app E n)) (M.app p t))) := by
  let _ := roster
  let _ := tables
  intro n nw t s st sy
  obtain ⟨nx,ny,ey,zy,m⟩ := bounds _ nw
  exact actual_short_copy_any_low_test pre issuer xt yt yt' ey ny zy nx sy m st (agree _ nw)

end IU13B2.Dyadic.InternalTree.Loom.RankSets
