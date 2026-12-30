import FirstJump.Minima.Internal.Basic
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Minima.Internal
universe u
variable {M : Model.{u}}
open Classical Computes RR.Internal
set_option maxHeartbeats 3400000
set_option maxRecDepth 5500
variable {Γ : Type u} {A : Ctx M Γ} {o a b c d f : Fn M}
variable {x y z r m U V W : Real M} {i j k n t s w : N M}

/-- Reindex an internal open level without changing its finite charges. -/
theorem copy_level (U : Real M) (j : N M) :
    ∃ W, (∀ k n, charge W k n = charge U j n) ∧
      ∀ k x, OpenAt W k x ↔ OpenAt U j x := by
  obtain ⟨W,e⟩ := mark_set (fun _ w => Mark U j w)
    (markD (RV.const U) (Num.const j) (Num.norm (IU823FO.V.root M)).hi)
  refine ⟨W,fun k n => ?_,fun k x => ?_⟩
  · have a : Hit W k n = Hit U j n := by
      funext v
      simp only [Hit,e]
    rw [charge,a]
    rfl
  simp only [OpenAt,e]

/-- The native finite-cost presentation in TwoTests is exactly outer
nullity of the actual set of exceptions, formed by separation in M. -/
theorem null_iff {P : Real M → Prop} (p : Region M P) :
    (∀ k, Thin P k) ↔
      ∃ F : M.obj, M.sub F (M.power M.omega) ∧
        (∀ r : Real M, M.mem r.v F ↔ P r) ∧ FairNull M F := by
  constructor
  · intro h
    obtain ⟨F,v⟩ := sep (M.power M.omega) (p (RV.view (IU823FO.V.root _)))
    have e (r : Real M) : M.mem r.v F ↔ P r := by
      rw [v,view_eq,and_iff_right ((M.power_spec _ _).mpr r.sub)]
    refine ⟨F,fun _ a => ((v _).mp a).1,e,fun n => ?_⟩
    obtain ⟨U,t,s⟩ := h (S n)
    obtain ⟨W,b,l⟩ := copy_level U (S n)
    refine ⟨W,fun i => ?_,fun r g => (l _ _).mpr (s _ ((e r).mp g))⟩
    rw [b]
    exact (bound_iff _ _).mp t _
  rintro ⟨F,_,e,c⟩ k
  obtain ⟨U,a,t⟩ := c k
  obtain ⟨W,b,l⟩ := copy_level U 0
  refine ⟨W,(bound_iff _ _).mpr ?_,fun r q => (l _ _).mpr (t r ((e r).mpr q))⟩
  intro n
  rw [b]
  have d := a n
  rw [stretch_s] at d
  exact ll (leP _ _) d

theorem twoTests_iff_fairNull :
    TwoTests y x m ↔ ∃ V W, UniformOpen x V ∧ UniformOpen (jump y) W ∧ Budget W ∧
      ∀ j, OpenAt V j m ∧ ∃ F : M.obj, M.sub F (M.power M.omega) ∧
        (∀ r : Real M, M.mem r.v F ↔ OpenAt V j r ∧ ¬OpenAt W j r) ∧ FairNull M F := by
  unfold TwoTests
  apply exists_congr
  intro v
  apply exists_congr
  intro w
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  apply and_congr_right
  intro _
  exact null_iff (P:=fun r => OpenAt v i r ∧ ¬OpenAt w i r)
    (fun r => (openR _ _ r).and (openR _ _ r).neg)

end FirstJump.Minima.Internal
