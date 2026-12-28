import IU13BNativeMSLevyRetainedOrdinal
import IU13BNativeMSGlobalRankStock
import IU13BNativeMSCountableKeys

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B2.Dyadic.InternalTree.Loom IU13B1.Large
namespace IU13B1.NativeProjection
variable {M : ZFCModel.{0}}

/-- Bound the original internally coded dependent stock without
choosing an external enumeration of its fibers. -/
theorem native_model_labelled_stock_cardinal {κ S Y V N : M.obj}
    (inf : M.InfiniteCard κ) (count : M.AtMost S κ)
    (ym : M.Map Y S V)
    (rows : ∀ s, M.mem s S → M.AtMost (M.app Y s) κ)
    (shape : ∀ q, M.mem q N → ∃ s b, q = M.ordered s b ∧
      M.mem s S ∧ M.mem b (M.app Y s)) :
    M.AtMost N κ := by
  obtain ⟨R,r⟩ := M.relate S N (M.env Y)
    (fun w => ∃ b D, w 1 = M.ordered (w 0) b ∧ M.atPair (w 2) (w 0) D ∧ M.mem b D)
    (by sets16410)
  change M.Rel S N R (fun s q => ∃ b D, q = M.ordered s b ∧ M.atPair Y s D ∧ M.mem b D) at r
  refine cover_bound (r := R) inf count ?_ ?_
  · intro q qN
    obtain ⟨s,b,e,ss,by'⟩ := shape _ qN
    exact ⟨_,ss,(r.2 _ _ ss qN).mpr ⟨b,_,e,(ym.2 _ ss).2,by'⟩⟩
  · intro s ss W w
    obtain ⟨Q,q⟩ := M.relate W (M.app Y s) (M.env s)
      (fun v => v 0 = M.ordered (v 2) (v 1)) (by sets16410)
    change M.Rel W (M.app Y s) Q (fun z b => z = M.ordered s b) at q
    refine IU16410.ZFCModel.trans (disjoint_codes q ?_ ?_) (rows _ ss)
    · intro z zw
      obtain ⟨zN,sz⟩ := (w _).mp zw
      obtain ⟨b,D,e,sd,bd⟩ := (r.2 _ _ ss zN).mp sz
      exact ⟨_,(map_at ym sd).symm ▸ bd,e⟩
    · intro x z b _ _ _ xb zb
      exact xb.trans zb.symm

/-- Exact cardinal bound for the original weak-rank node stock. Each
key is an actual pair of finite bit prefixes, and each candidate
fiber uses the genuine sorted ordinal-label stock for that key. -/
theorem native_weak_label_rank_cardinal {κ J S C Y V N : M.obj}
    (o : M.Ordinal κ) (inf : M.InfiniteCard κ) (wκ : M.mem M.omega κ)
    (ym : M.Map Y S V)
    (keys : ∀ s, M.mem s S → ∃ j n z a,
      WeakStageKey M s j n z a ∧ M.mem j M.omega ∧ M.mem n M.omega ∧
      M.sub z n ∧ M.sub a n)
    (stages : ∀ s, M.mem s S → ∃ i A B X p μ, M.mem i M.omega ∧
      SortedLabelStage M κ J i A B X (M.app Y s) p μ)
    (sub : ∀ s, M.mem s S → M.sub (M.app C s) (M.app Y s))
    (shape : ∀ q, M.mem q N → ∃ s b, q = M.ordered s b ∧
      M.mem s S ∧ M.mem b (M.app C s)) :
    M.AtMost N κ := by
  obtain ⟨K,small,key⟩ := actual_weak_stage_keys_countable M
  have ks : M.sub S K := fun s ss => (key _).mpr (keys _ ss)
  have sk : M.AtMost S κ := IU16410.ZFCModel.trans (sub_bound ks)
    (IU16410.ZFCModel.trans small (sub_bound (o.1 _ wκ)))
  refine native_model_labelled_stock_cardinal inf sk ym ?_ ?_
  · intro s ss
    obtain ⟨i,A,B,X,p,μ,iw,stage⟩ := stages _ ss
    exact native_sorted_label_stock_at_most o inf wκ iw stage
  · intro q qN
    obtain ⟨s,b,e,ss,bc⟩ := shape _ qN
    exact ⟨_,_,e,ss,sub _ ss _ bc⟩

end IU13B1.NativeProjection
