import IU13BNativeMSCurriedOriginalRows
import IU13BNativeMSGameFailureBank
import IU13BNativeMSGlobalTestGrid
import IU13BNativeMSCandidateTowerRows

namespace IU13B1.NativeProjection
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Loom
open IU13B2.Dyadic.InternalTree.Loom.ClosedCertificate
open IU13B1.Skipped IU13B1.Large
variable {M : ZFCModel.{0}}

theorem actual_numeric_game_failure_retains_raw_rows_and_tests
    {κ U V J H F d π i q q₀ S T A I₀ z₀ B D₀ L K x l r
      Keys AB BB Pack Y N CY CN : M.obj}
    (mk : Measurable M κ) (hU : Ultra M κ U) (nu : NormalMeasure M κ U)
    (ok : M.Ordinal κ) (wk : M.mem M.omega κ)
    (jm : M.Map J M.omega V)
    (start : M.app J M.empty = M.singleton (M.singleton M.empty))
    (step : ∀ n, M.mem n M.omega → ∃ X,
      (∀ t, M.mem t X ↔ M.Map t (M.succ n) κ) ∧
      FiniteSuccSpec M n U (M.app J n) X (M.app J (M.succ n)))
    (power : ∀ n, M.mem n M.omega → PowerScope M n κ (M.app J n) ∧
      CompleteOn M κ (M.app J n) ∧ LargePred M (M.app J n) (IncreasingWord M n) ∧
      ∃ X, (∀ t, M.mem t X ↔ M.Map t n κ) ∧
        PowerFilter M X (M.app J n) ∧ PowerDecision M X (M.app J n))
    (word : words M F) (dm : M.Map d F M.omega) (di : M.InjOn d F)
    (grid : Grid M π) (iw : M.mem i M.omega) (pair : Pairing M q)
    (book : Codebook M A I₀ z₀ B D₀) (root : M.mem x A)
    (numeric : ∀ a b, real M a → M.Map b M.omega M.omega →
      (NumericFrozenTest M q₀ S false a b ↔ FrozenTest M A I₀ z₀ B D₀ L K x false a b))
    (table : ∀ n u s, M.mem n M.omega → M.sub u n → M.Map s n M.omega →
      (M.atPair T (M.ordered n u) s ↔
        NORPrefix M M.omega A L K I₀ z₀ B D₀ n u s ∧ SignedPrefix M I₀ z₀ x s false))
    (keys : M.Product M.omega (M.power M.omega) Keys) (hm : M.Map H M.omega M.omega)
    (ym : M.Map Y Keys CY) (nm : M.Map N Keys CN)
    (read : ∀ s, M.mem s Keys →
      StageFieldRead M .labels (M.app Pack s) (M.app Y s) ∧
      StageFieldRead M .measure (M.app Pack s) (M.app N s) ∧
      PowerFilter M (M.app Y s) (M.app N s) ∧ CompleteOn M κ (M.app N s) ∧
      ∀ D, M.mem D (M.app N s) → M.sub D (M.app Y s))
    (bankRead : ∀ n a Q R C D, M.mem n M.omega →
      PassingWords M F π i q T M.omega M.empty a M.empty M.empty Q →
      M.Rel Q Q R (KBLtWord M) → NumberCut M Q d n C → OrderCut M R C D →
      ∃ u, M.sub u (M.app H n) ∧ same M (M.app H n) a u ∧
        C = M.app AB (M.ordered n u) ∧ D = M.app BB (M.ordered n u) ∧
        PackStage M κ M.omega J (M.app AB (M.ordered n u)) (M.app BB (M.ordered n u))
          (M.app Pack (M.ordered n u)))
    (notGame : ¬NumericGame M π i q₀ S l r) :
    ∃ I Q JF CF VF VN FY FN DStock W D C,
      (∀ t, M.mem t I ↔ ∃ z a, real M z ∧ real M a ∧ t = M.ordered z a ∧ Inputs M π l r z a) ∧
      M.Map Q I (M.power F) ∧ M.Map CF I JF ∧ M.Map FY I VF ∧ M.Map FN I VN ∧
      M.Map D I DStock ∧ M.Map C Keys (M.power (M.sUnion CY)) ∧
      (∀ z a, M.mem (M.ordered z a) I → PassingWords M F π i q T
        M.omega M.empty a M.empty M.empty (M.app Q (M.ordered z a))) ∧
      (∀ a, M.mem a I → M.Map (M.app CF a) M.omega Keys) ∧
      (∀ z a n, M.mem (M.ordered z a) I → M.mem n M.omega →
        ∃ u, ExactBitPrefix M (M.app H n) a u ∧
          M.app (M.app CF (M.ordered z a)) n = M.ordered n u ∧
          M.app (M.app FY (M.ordered z a)) n = M.app Y (M.ordered n u) ∧
          M.app (M.app FN (M.ordered z a)) n = M.app N (M.ordered n u)) ∧
      (∀ t, M.mem t I → FailingTests M κ (M.app Q t) W (M.app D t)
        (M.app FY t) (M.app FN t) M.omega) ∧
      ∀ s, M.mem s Keys → M.mem (M.app C s) (M.app N s) ∧
        M.sub (M.app C s) (M.app Y s) ∧ GlobalTestMeet M CF D I M.omega s (M.app C s) := by
  obtain ⟨I,small,inputs⟩ := actual_full_candidate_pair_stock (l := l) (r := r) grid ok wk hU
  have shape t (ti : M.mem t I) : ∃ z a, t = M.ordered z a := by
    obtain ⟨z,a,_,_,e,_⟩ := (inputs _).mp ti
    exact ⟨z,a,e⟩
  obtain ⟨Q,qm,raw⟩ := full_rejection_word_family (π := π) (i := i) (q := q) (T := T) (F := F) shape
  obtain ⟨P,prod⟩ := M.cartesian I M.omega
  obtain ⟨JF,CF,VF,VN,FY,FN,fm,fym,fnm,cf,yf,nf,link,visible⟩ :=
    actual_curry_same_original_rows prod keys hm shape ym nm
  have keyRead j a u (jw : M.mem j M.omega) (p : ExactBitPrefix M (M.app H j) a u) :
      M.mem (M.ordered j u) Keys :=
    (keys _).mpr ⟨j,u,jw,(M.laws.power_spec _ _).mpr
      (fun v hv => M.omega_ord.1 _ (hm.2 _ jw).1 _ ((p _).mp hv).1),rfl⟩
  have lv z a j (mem : M.mem (M.ordered z a) I) (jw : M.mem j M.omega) :
      ∃ u, ExactBitPrefix M (M.app H j) a u ∧
        StageFieldRead M .labels (M.app Pack (M.ordered j u)) (M.app (M.app FY (M.ordered z a)) j) := by
    obtain ⟨u,p,e⟩ := visible _ _ _ mem jw
    exact ⟨u,p,((link _ _ mem jw).1.trans (congrArg (M.app Y) e)).symm ▸
      (read _ (keyRead _ _ _ jw p)).1⟩
  have nv z a j (mem : M.mem (M.ordered z a) I) (jw : M.mem j M.omega) :
      ∃ u, ExactBitPrefix M (M.app H j) a u ∧
        StageFieldRead M .measure (M.app Pack (M.ordered j u)) (M.app (M.app FN (M.ordered z a)) j) := by
    obtain ⟨u,p,e⟩ := visible _ _ _ mem jw
    exact ⟨u,p,((link _ _ mem jw).2.trans (congrArg (M.app N) e)).symm ▸
      (read _ (keyRead _ _ _ jw p)).2.1⟩
  have law := actual_raw_candidate_towers_are_bank_rows mk hU nu jm start step power
    word dm di grid pair yf nf bankRead lv nv raw
  obtain ⟨DStock,W,D,dMap,tests⟩ := actual_numeric_game_failure_has_joint_tower_tests
    grid iw pair word book root numeric table (fun t tt => (inputs _).mp tt)
    qm fym fnm yf nf raw law notGame
  obtain ⟨C,cMap,cRead⟩ := all_weak_stages_receive_joint_tests ok wk small fm cf dMap nm
    (fun s h => (read _ h).2.2.1) (fun s h => (read _ h).2.2.2.1)
    (L := M.power (M.sUnion CY))
    (fun s X h x => ⟨(read _ h).2.2.2.2 _ x,(M.laws.power_spec _ _).mpr
      (fun b bb => (M.laws.union_spec _ _).mpr ⟨_,(ym.2 _ h).1,(read _ h).2.2.2.2 _ x _ bb⟩)⟩)
    tests nf (fun t j h jw => (link _ _ h jw).2)
  refine ⟨I,Q,JF,CF,VF,VN,FY,FN,DStock,W,D,C,inputs,qm,fm,fym,fnm,dMap,cMap,
    raw,(fun a h => cf a h),?_,tests,cRead⟩
  intro z a j h w
  obtain ⟨u,p,e⟩ := visible _ _ _ h w
  exact ⟨u,p,e,(link _ _ h w).1.trans (congrArg (M.app Y) e),
    (link _ _ h w).2.trans (congrArg (M.app N) e)⟩

end IU13B1.NativeProjection
