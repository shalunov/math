import IU13BNativeMSExtendNormal

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
variable {M : ZFCModel.{0}}

theorem support_rows_small {k B U I R : M.obj}
    (dec : PowerDecision M B U) (complete : CompleteOn M k U)
    (scope : ∀ A, M.mem A U → M.sub A B) (size : Small M k I) :
    ∃ X, M.mem X U ∧ ConstantRows M I R X := by
  obtain ⟨d,dk,f,fm,fi⟩ := size
  obtain ⟨P,p⟩ := M.relate d B (push f (M.env R))
    (fun s => ∃ i, M.atPair (s 2) i (s 0) ∧ M.atPair (s 3) i (s 1)) (by sets16410)
  change M.Rel d B P (fun j x => ∃ i, M.atPair f i j ∧ M.atPair R i x) at p
  obtain ⟨S,s⟩ := M.relate d U (M.env P)
    (fun s => ∀ x y, M.mem x (s 1) → M.mem y (s 1) →
      (M.atPair (s 2) (s 0) x ↔ M.atPair (s 2) (s 0) y)) (by sets16410)
  change M.Rel d U S (fun j X => ∀ x y, M.mem x X → M.mem y X →
    (M.atPair P j x ↔ M.atPair P j y)) at s
  obtain ⟨Z,mZ,read⟩ := select s (by
    intro j jd
    obtain ⟨D,hD⟩ := M.cut B (push P (M.env j))
      (fun s => M.atPair (s 1) (s 2) (s 0)) (by sets16410)
    change ∀ x, M.mem x D ↔ M.mem x B ∧ M.atPair P j x at hD
    rcases dec D (fun x hx => ((hD x).mp hx).1) with hd|⟨Y,hY,avoid⟩
    · exact ⟨D,hd,fun x y hx hy => ⟨fun _ => ((hD y).mp hy).2,fun _ => ((hD x).mp hx).2⟩⟩
    · exact ⟨Y,hY,fun x y hx hy =>
        ⟨fun xp => (avoid x hx ((hD _).mpr ⟨scope _ hY _ hx,xp⟩)).elim,
          fun yp => (avoid y hy ((hD _).mpr ⟨scope _ hY _ hy,yp⟩)).elim⟩⟩)
  obtain ⟨X,hX,sX⟩ := complete _ _ dk mZ
  refine ⟨X,hX,fun i ii x y xx yx => ?_⟩
  have fD := fm.2 _ ii
  have fromF z (zx : M.mem z X) : M.atPair P (M.app f i) z ↔ M.atPair R i z := by
    rw [p.2 _ _ fD.1 (scope _ hX _ zx)]
    constructor
    · rintro ⟨j,ff,jr⟩
      have eq := fi _ _ ((pair_domain fm ff).1) ii (map_at fm ff)
      exact eq ▸ jr
    · exact fun a => ⟨i,fD.2,a⟩
  exact (fromF _ xx).symm.trans ((read _ fD.1 _ _ (sX _ fD.1 _ xx) (sX _ fD.1 _ yx)).trans (fromF _ yx))

end IU13B1.Large
