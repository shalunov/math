import FourTotals1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {Q R f Z b x y : M.obj}

theorem total_unique (a : RealOp M Q R f Radius.sum) (c : CutLine M Q R)
    (h : FiniteMoment M Q R f Z b x) (k : FiniteMoment M Q R f Z b y) : x = y := by
  have code : Four M R (fun r t _ _ => r = t) := by
    obtain ⟨V,w⟩ := M.cartesian R R
    obtain ⟨T,p⟩ := M.relate V V (M.env R)
      (fun s => ∃ r, s 0 = M.ordered r r) (by sets16410)
    refine ⟨T,fun _ _ _ _ hr ht hu hv => (p.2 _ _ (prod_hit w hr ht) (prod_hit w hu hv)).trans ?_⟩
    exact ⟨fun ⟨_,e⟩ => (ordered_inj e).1.trans (ordered_inj e).2.symm,by rintro rfl; exact ⟨_,rfl⟩⟩
  exact four_totals a c h k h k code rfl
    (by rintro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl; rfl) (fun _ _ => rfl)

theorem double_code (a : RealOp M Q R f Radius.sum) : Four M R (DoubleTest M f) := by
  obtain ⟨V,w⟩ := M.cartesian R R
  obtain ⟨T,p⟩ := M.relate V V (M.env f)
    (fun s => ∃ r t u, M.atPair (s 2) (s 0) r ∧ M.atPair (s 2) (s 1) t ∧
      Mult M (s 2) t t u ∧ M.sub r u) (by unfold Mult; sets16410)
  change M.Rel V V T (fun x y => ∃ r t u, M.atPair f x r ∧ M.atPair f y t ∧
    Mult M f t t u ∧ M.sub r u) at p
  refine ⟨T,fun x y z t hx hy hz ht =>
    (p.2 _ _ (prod_hit w hx hy) (prod_hit w hz ht)).trans ?_⟩
  obtain ⟨_,u,m⟩ := a.2.1
  have r := a.closed hz ht
  constructor
  · rintro ⟨v,d,e,h1,h2,h3,h4⟩
    have e1 : joinVal M f x y = v := map_at m h1
    have e2 : joinVal M f z t = d := map_at m h2
    subst v d
    rw [← (a.read r r).mp h3] at h4
    exact h4
  exact fun g => ⟨_,_,_,(m.2 _ (prod_hit u hx hy)).2,(m.2 _ (prod_hit u hz ht)).2,
    (a.read r r).mpr rfl,g⟩

theorem no_fails_addition (a : RealOp M Q R f Radius.sum) (c : CutLine M Q R) :
    ¬FailsAddition M Q R f := by
  rintro ⟨_,_,_,_,_,_,_,_,_,h1,h2,h3,h4,per,bad⟩
  apply bad
  refine four_totals a c h1 h2 h3 h4 (double_code a) ?_ ?_ per
  · have q := (c _).mpr (zero_cut a.1)
    unfold DoubleTest
    rw [a.add_zero c q,a.add_zero c q]
    exact fun _ h => h
  intro l m n r s t u v hl hm hn hr hs ht hu hv g j
  have k := a.closed hn hr
  have p := a.closed hu hv
  unfold DoubleTest
  rw [a.add_mix c hl hs hm ht,a.add_mix c hn hu hr hv,a.add_mix c k p k p]
  exact a.add_le c (a.closed hl hm) (a.closed hs ht) (a.closed k k) (a.closed p p) g j

end IU1796.History
