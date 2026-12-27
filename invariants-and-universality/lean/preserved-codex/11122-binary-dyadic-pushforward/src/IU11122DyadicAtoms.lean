import IU11122DyadicCumulative

set_option maxHeartbeats 14000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L Q T X Y Z U H S W I J R₀ τ σ eMap : V.obj}
variable {m α β δ γ π ρ θ : V.obj} {A₀ B₀ C₀ D₀ M₀ N₀ : N V}

theorem signed_singleton (hs : ∀ y, V.mem y S ↔ SignedCut V y)
    (rc : Rays V S c) (mz : V.mem z S) : V.mem (V.singleton z) c := by
  obtain ⟨Q,hq⟩ := signed_pool V
  obtain ⟨J,jp⟩ := V.cartesian V.omega V.omega
  have en : Enumerated V Q := onto_of_small (signed_count jp hq)
    ⟨_,(hq _).mpr (sign_plus 0 N.one_pos)⟩
  let rel : GroundRelation V := fun s q u => (V.mem q u ↔ V.mem q (s 0))
  have dr : InternallyCodedRelation V rel := fun idx q u =>
    (D.atom V q u).iff (D.atom V q (idx 0))
  obtain ⟨e,me,he⟩ := realize_observed rc.1 (obs_all rc.1 en dr (V.env z) (by
    intro q _
    change Observed V S c (fun u => V.mem q u ↔ V.mem q z)
    by_cases h : V.mem q z
    · exact obs_congr (obs_ray rc q) fun _ _ => ⟨fun t => iff_of_true t h,fun t => t.mpr h⟩
    exact obs_congr (obs_not rc.1 (obs_ray rc q)) fun _ _ =>
      ⟨fun k => iff_of_false k h,fun k => mt k.mp h⟩))
  have eq : e = V.singleton z := by
    apply V.laws.ext
    intro y
    rw [he,singleton_iff V.laws]
    constructor
    · rintro ⟨my,agree⟩
      apply V.laws.ext
      intro q
      by_cases sq : SignedQ V q
      · exact agree q ((hq _).mpr sq)
      exact iff_of_false (fun m => sq ((((hs _).mp my).2.2.1 _ m).1))
        (fun m => sq ((((hs _).mp mz).2.2.1 _ m).1))
    rintro rfl
    exact ⟨mz,fun _ _ => Iff.rfl⟩
  exact eq ▸ me

variable (fair : FairProduct V.toSets V.one j x b μ)
include fair

theorem scarce_null (hd : Dyadic V d) (me : V.mem e b)
    (uniq : ∀ u v, V.mem u e → V.mem v e → u = v) : V.app μ e = V.empty := by
  by_cases ex : ∃ u, V.mem u e
  · obtain ⟨u,mu⟩ := ex
    have h := (V.laws.power_spec _ _).mp (fair.2.2.1.1.1 _ me) _ mu
    have eq : e = V.singleton u := V.laws.ext _ _ fun v =>
      (show V.mem v e ↔ v = u from ⟨fun m => uniq v u m mu,fun k => k.symm ▸ mu⟩).trans
        (singleton_iff V.laws _ _).symm
    rw [eq];exact (branch_null fair hd h).2.1
  have eq : e = V.empty := V.laws.ext _ _ fun v =>
    iff_of_false (fun m => ex ⟨v,m⟩) (V.laws.empty_spec _)
  rw [eq]; exact fair.2.2.2.1.2.2.2.1

theorem dyadic_fiber_null (ev : BinaryEval V x d S F) (me : V.mem e b)
    (pre : Pre V.toSets x F (V.singleton z) e) (n k : N V)
    (principal : Principal V (plusQ k (ev.dy.width n)) z) : V.app μ e = V.empty := by
  have cases' (t) (mt : V.mem t e) :
      TailCode V x n k false t ∨ ∃ a, k = a+1 ∧ TailCode V x n a true t := by
    obtain ⟨m,h⟩ := (pre t).mp mt
    apply (canonical_class ev m n k).mp
    rw [(singleton_iff V.laws _ _).mp h]
    exact principal
  have uniq {w} (wm : ∀ t, V.mem t w → V.mem t e ∧ ¬ TailCode V x n k false t) :
      ∀ u v, V.mem u w → V.mem v w → u = v := by
    intro u v mu mv
    obtain ⟨a,eq,hu⟩ := (cases' _ (wm _ mu).1).resolve_left (wm _ mu).2
    obtain ⟨b,eq',hv⟩ := (cases' _ (wm _ mv).1).resolve_left (wm _ mv).2
    obtain rfl := next_injective (eq.symm.trans eq')
    exact tail_unique fair hu hv
  by_cases ex : ∃ u, TailCode V x n k false u
  · obtain ⟨u,cu⟩ := ex
    obtain ⟨m,h,_⟩ := branch_null fair ev.dy cu.1
    refine split_null V.laws fair.2.2.2.1 me m h (fun w mw dw => scarce_null fair ev.dy mw (uniq ?_))
    intro t mt
    obtain ⟨l,r⟩ := (dw t).mp mt
    exact ⟨l,fun ct => r ((singleton_iff V.laws _ _).mpr (tail_unique fair ct cu))⟩
  exact scarce_null fair ev.dy me (uniq (fun t m => ⟨m,fun h => ex ⟨t,h⟩⟩))

end
end IU11122
