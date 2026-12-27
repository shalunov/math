import ScoreGraph1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {s : ScalarSystem M} {W F E H : M.obj}

theorem moment_graph (h : Bank s W F) (o : Curve s) : ∃ H, Moments o W H := by
  obtain ⟨H,e⟩ := M.relate F s.R
    (push M.empty (push M.omega (push W (push s.Q (push s.R (push s.f (push F (M.env o.P))))))))
    (fun u => ∃ z, M.mem z (u 8) ∧ Total M (u 2) (u 3) (u 4) (u 5) (u 6) (u 7) z (u 1) ∧
      ∀ i a b, M.atPair (u 0) i a → M.atPair (u 9) a b → M.atPair z i b)
    (by repeat first | apply dTotal | apply D.atom | apply D.atPair |
          apply D.both | apply D.imp | apply D.some | apply D.every)
  change M.Rel F s.R H (fun x y => ∃ z, M.mem z F ∧ Total M M.empty M.omega W s.Q s.R s.f z y ∧
      ∀ i a b, M.atPair x i a → M.atPair o.P a b → M.atPair z i b) at e
  refine ⟨H,?_⟩
  intro x a ha
  obtain ⟨v,eq,t⟩ := moment_read o x
  rw [e.2 _ _ (h.contains x) ha]
  constructor
  · rintro ⟨z,hz,j,k⟩
    obtain ⟨z,rfl⟩ := (h _).mp hz
    have d : z = v := by
      apply Vec.unique
      intro i hi
      rw [t _ hi]
      exact MagnitudeCut.unique (map_at z.map (k _ _ _ (x.map.2 _ hi).2
        (o.exponent.map.2 _ (x.map.2 _ hi).1).2))
    rw [← eq,← d]
    exact z.sum_eq ha j
  · rintro rfl
    refine ⟨_,h.contains v,eq ▸ v.read.2.2,?_⟩
    intro i u b hi hp
    have m := (pair_domain x.map hi).1
    rw [← map_at x.map hi] at hp
    have f := congrArg MagnitudeCut.obj (t _ m)
    rw [← map_at o.exponent.map hp]
    change M.app v.raw i = M.app o.P (M.app x.raw i) at f
    exact f ▸ (v.map.2 _ m).2

end IU1796.Lower
