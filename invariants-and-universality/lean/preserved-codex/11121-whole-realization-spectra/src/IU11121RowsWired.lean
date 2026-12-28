import IU11121RowsBoard
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


theorem wired_panel (P : Data V V.omega x b c f g) (rank : Ranks V x b g l)
    (bi : BorelI V.toSets i B) (unit : OpenUnit V (V.app g x) i)
    (prod : Product V.toSets i B i B p d)
    (mu : V.Map u V.omega j) (ok : ∀ n, V.mem n V.omega → V.mem n E → ∃ v t,
      V.mem v V.two ∧ V.mem t V.omega ∧ V.app u n = V.ordered v t) (U : V.obj) :
    ∃ T, V.Map T V.omega d ∧ ∀ X Y, Recurrent V X → Recurrent V Y → ∀ n, V.mem n V.omega →
      (Lit V T (V.ordered (V.app l X) (V.app l Y)) n ↔ Tap V V.empty V.one U u E X Y n) := by
  obtain ⟨Q,a,rq,ma,oa⟩ := IU11122.ratio_codes V
  obtain ⟨r,hr⟩ := V.relate V.omega d (push V.empty (push V.one (push V.omega (push i
    (push x (push Q (push l (push U (push u (V.env E))))))))))
    (fun s => BoardOne V (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 9)
      (s 10) (s 11) (s 0) (s 1)) (by unfold BoardOne UpperTest; sets16410)
  obtain ⟨T,mT,ev⟩ := select hr
    (fun _ mn => switch_panel bi prod ⟨a,ma,oa⟩ mu ok x l U mn)
  refine ⟨T,mT,?_⟩
  intro X Y mX mY n mn
  have eq := ev n mn _ _ ((unit _).mpr (rank_inside P rank mX))
    ((unit _).mpr (rank_inside P rank mY)) _ (mu.2 _ mn).2
  have iff : Lit V T (V.ordered (V.app l X) (V.app l Y)) n ↔
      V.atPair (V.app T n) (V.app l X) (V.app l Y) :=
    ⟨fun ⟨_,e,m⟩ => (map_at mT e).symm ▸ m,fun m => ⟨_,(mT.2 _ mn).2,m⟩⟩
  rw [iff]
  by_cases on' : V.mem n E
  · obtain ⟨v,t,mv,mt,ax⟩ := ok _ mn on'
    rw [tap_axis mu mn on' ax]
    rcases (two_iff V.laws _).mp mv with rfl|rfl
    · rw [and_iff_right (rfl : V.empty = V.empty),or_iff_left (fun h => (one_ne V.laws).symm h.1)]
      exact ((eq.2 on' t mt).1 ax).trans (high_iff P rank rq mX mt)
    rw [and_iff_right (rfl : V.one = V.one),or_iff_right (fun h => one_ne V.laws h.1)]
    exact ((eq.2 on' t mt).2 ax).trans (high_iff P rank rq mY mt)
  exact (eq.1 on').trans (tap_direct mu mn on').symm

theorem wired_sampler (P : Data V V.omega x b c f g) (rank : Ranks V x b g l)
    (lb : Leb V.toSets i B μ) (unit : OpenUnit V (V.app g x) i)
    (prod : Product V.toSets i B i B p d) (en : IU11122.Enumerated V L)
    (mu : V.Map u V.omega j) (ok : ∀ n, V.mem n V.omega → V.mem n E → ∃ v t,
      V.mem v V.two ∧ V.mem t V.omega ∧ V.app u n = V.ordered v t) (U A : V.obj) :
    ∃ F, Meas V.toSets p d i B F ∧ ∀ X Y z, Recurrent V X → Recurrent V Y →
      V.mem z x → V.mem (V.app l z) i →
      (∀ n, V.mem n V.omega →
        (V.atPair z n V.one ↔ FormulaPass V L A n (Tap V V.empty V.one U u E X Y))) →
      V.app F (V.ordered (V.app l X) (V.app l Y)) = V.app l z := by
  obtain ⟨T,mT,ev⟩ := wired_panel P rank lb.1 unit prod mu ok U
  obtain ⟨F,meas,read⟩ := program_sampler P rank lb unit prod.2.1 mT en A
  refine ⟨F,meas,?_⟩
  intro X Y z mX mY mz hit h
  apply read _ _ ((prod_mem prod.1).mpr ⟨(unit _).mpr (rank_inside P rank mX),
    (unit _).mpr (rank_inside P rank mY)⟩) mz hit
  intro n mn
  rw [h _ mn]
  unfold FormulaPass
  apply forall_congr'
  intro i
  apply forall_congr'
  intro _
  exact exists_congr fun m => and_congr Iff.rfl (exists_congr fun Z => and_congr Iff.rfl
    (exists_congr fun H => and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun r =>
      forall_congr' fun mr => forall_congr' fun _ => iff_congr Iff.rfl (ev X Y mX mY r mr).symm))))

end
end IU11121.Spectra.FreshRows
