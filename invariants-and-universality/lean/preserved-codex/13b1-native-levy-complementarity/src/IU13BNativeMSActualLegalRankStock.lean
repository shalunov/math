import IU13BNativeMSRankStockShape
import IU13BNativeMSOriginalActiveLegal
import IU13BNativeMSWeakLabelDomain
import IU13BNativeMSGlobalRankCardinal
import IU13BNativeMSCompatibleCuts

namespace IU13B1.NativeProjection
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Loom
open IU13B1.Skipped IU13B1.Large
variable {M : ZFCModel.{0}}

theorem actual_legal_raw_rank_stock_at_most_original_kappa
    {κ J π H l r I S C V QMap Tests ST W FY FN F d i q T A B Y CY N : M.obj}
    (ok : M.Ordinal κ) (inf : M.InfiniteCard κ) (wk : M.mem M.omega κ)
    (grid : Grid M π) (word : words M F) (dm : M.Map d F M.omega) (di : M.InjOn d F)
    (hm : M.Map H M.omega M.omega) (loc : WeakRawRosterLocality M F d π i q T H)
    (candidates : ∀ z a, real M z → real M a → Inputs M π l r z a →
      M.mem (M.ordered z a) I)
    (raw : ∀ z a, M.mem (M.ordered z a) I → PassingWords M F π i q T
      M.omega M.empty a M.empty M.empty (M.app QMap (M.ordered z a)))
    (ym : M.Map Y S CY) (cm : M.Map C S V)
    (stageShape : ∀ t, M.mem t S → ∃ j n z a, WeakStageKey M t j n z a ∧
      WeakCandidateStage M π H l r M.omega j n z a ∧ AllEarlierWindows M H j n)
    (legal : ∀ s j n z a, M.mem s S → WeakStageKey M s j n z a →
      M.mem (M.app C s) (M.app N s) ∧ ∀ g, M.mem g (M.app C s) ↔
        M.mem g (M.app Y s) ∧ GlobalEarlierCandidateTests M I Tests M.omega z a j n g)
    (stages : ∀ s, M.mem s S → ∃ j X p, M.mem j M.omega ∧
      SortedLabelStage M κ J j (M.app A s) (M.app B s) X (M.app Y s) p (M.app N s))
    (stageRaw : ∀ s j n z a, M.mem s S → WeakStageKey M s j n z a →
      NativeWeakRawRow M F d π i q T j a (M.app A s) (M.app B s))
    (tests : M.Map Tests I ST) (bad : ∀ t, M.mem t I → FailingTests M κ (M.app QMap t) W
      (M.app Tests t) (M.app FY t) (M.app FN t) M.omega) :
    ∃ U R, M.AtMost U κ ∧
      (∀ s g, M.mem (M.ordered s g) U ↔ M.mem s S ∧ M.mem g (M.app C s)) ∧
      M.Rel U U R (WeakLabelRankEdge M) ∧ InternallyWellFounded M U R := by
  have dom := actual_full_path_recovers_weak_label_domains word dm di hm loc candidates raw
    (S := S) (C := C) (k := κ) (fun s j n z a g ss key cg => by
      obtain ⟨k,m,z',a',key',act,windows⟩ := stageShape _ ss
      obtain ⟨ek,em,ez,ea⟩ := weak_stage_key_unique key' key
      subst k; subst m; subst z'; subst a'
      obtain ⟨Q,R,p,_,num,_⟩ := stageRaw _ _ _ _ _ ss key
      obtain ⟨i,X,h,iw,stage⟩ := stages _ ss
      exact ⟨act.1,windows,Q,M.app A s,p,num,(stage.labels _).mp (((legal _ _ _ _ _ ss key).2 _).mp cg).1⟩)
  obtain ⟨U,R,ur,shape,rel,wf⟩ := actual_weak_global_relation_retains_stock_shape grid candidates cm
    (fun s ss => by
      obtain ⟨j,n,z,a,key,act,_⟩ := stageShape _ ss
      exact ⟨j,n,z,a,key,act⟩)
    (fun s j n z a g ss key cg => (((legal _ _ _ _ _ ss key).2 _).mp cg).2) tests bad dom
  refine ⟨U,R,?_,ur,rel,wf⟩
  exact native_weak_label_rank_cardinal ok inf wk ym
    (fun s ss => by
      obtain ⟨j,n,z,a,key,act,_⟩ := stageShape _ ss
      exact ⟨j,n,z,a,key,act.1,act.2.1,act.2.2.2.2.1,act.2.2.2.2.2.1⟩)
    (fun s ss => by
      obtain ⟨j,X,p,jw,h⟩ := stages _ ss
      exact ⟨j,_,_,X,p,_,jw,h⟩)
    (fun s ss g cg => by
      obtain ⟨j,n,z,a,key,_,_⟩ := stageShape _ ss
      exact (((legal _ _ _ _ _ ss key).2 _).mp cg).1) shape

end IU13B1.NativeProjection
