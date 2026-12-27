import MinkowskiPairs1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {Q R f g T U p P B u : M.obj}

theorem scale_code (a : RealOp M Q R g Times) (m : M.Map B R R) (hu : M.mem u R) :
    Four M R (fun x y _ _ => M.app B y = joinVal M g u (M.app B x)) := by
  obtain ⟨V,w⟩ := M.cartesian R R
  obtain ⟨H,r⟩ := M.relate V V (push B (push g (M.env u)))
    (fun s => ∃ x y i j, s 0 = M.ordered x y ∧ M.atPair (s 2) x i ∧ M.atPair (s 2) y j ∧
      Mult M (s 3) (s 4) i j) (by unfold Mult; sets16410)
  change M.Rel V V H (fun α _ => ∃ x y i j, α = M.ordered x y ∧ M.atPair B x i ∧
    M.atPair B y j ∧ Mult M g u i j) at r
  refine ⟨H,fun x y z t hx hy hz ht => (r.2 _ _ (prod_hit w hx hy) (prod_hit w hz ht)).trans ?_⟩
  have o := a.read (u := M.app B y) hu (m.2 _ hx).1
  constructor
  · rintro ⟨_,_,i,j,v,b,c,q⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj v
    obtain rfl := map_at m b
    obtain rfl := map_at m c
    exact (o.mp q).symm
  exact fun h => ⟨_,_,_,_,rfl,(m.2 _ hx).2,(m.2 _ hy).2,o.mpr h.symm⟩

def PairScale (M : ZFCModel.{0}) (R f g B P : M.obj) :=
  ∀ u x y, M.mem u R → M.mem x R → M.mem y R →
    PairLength M f B P (joinVal M g u x) (joinVal M g u y) =
      joinVal M g u (PairLength M f B P x y)

theorem no_fails_scaling (e : Exponent M Q R T U p f P) (m : RootGraph M R P B)
    (a : RealOp M Q R g Times) (k : PairScale M R f g B P) : ¬FailsScaling M Q R f g B := by
  rintro ⟨_,_,_,_,_,_,h1,h2,hu,t,bad⟩
  apply bad
  refine four_totals e.add e.line h1 h2 h1 h2 (scale_code a m.1 hu) ?_ ?_ t
  · rw [m.zero e,a.zero_right e.line hu]
  intro x y _ _ s v _ _ hx hy _ _ hs hv _ _ i j
  have h := k _ _ _ hu (m.1.2 _ hx).1 (m.1.2 _ hs).1
  unfold PairLength pSum at h
  rw [← i,← j,(m.2.1 _ hy).1,(m.2.1 _ hv).1,(m.2.1 _ hx).1,(m.2.1 _ hs).1] at h
  exact h

theorem scalar_pairs (e : Exponent M Q R T U p f P) (m : RootGraph M R P B)
    (a : RealOp M Q R g Times) (h : ScalarCounterexample M Q R f g B) :
    ¬PairTriangle M R f B P ∨ ¬PairScale M R f g B P := by
  rcases h with h|h|h
  · exact .inl (fun k => no_fails_minkowski e m k h)
  · exact .inr (fun k => no_fails_scaling e m a k h)
  · exact (no_fails_addition e.add e.line h).elim

end IU1796.History
