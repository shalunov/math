import IU13BNativeMSWeakLabelDomain
import CountableFamilies16410
import DyaFiniteBounds

namespace IU13B1.NativeProjection
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B2.Dyadic
open IU13B1.Large
variable {M : ZFCModel.{0}}

theorem actual_finite_bit_stock_countable (M : ZFCModel.{0}) :
    ∃ B, M.AtMost B M.omega ∧ ∀ a, M.mem a B ↔ ∃ n, M.mem n M.omega ∧ M.sub a n := by
  obtain ⟨B,b⟩ := M.cut (M.power M.omega) (M.env M.omega)
    (fun s => ∃ n, M.mem n (s 1) ∧ M.sub (s 0) n) (by sets16410)
  change ∀ a, M.mem a B ↔ M.mem a (M.power M.omega) ∧ ∃ n, M.mem n M.omega ∧ M.sub a n at b
  have read a : M.mem a B ↔ ∃ n, M.mem n M.omega ∧ M.sub a n := by
    exact (b _).trans ⟨And.right,fun ⟨n,nw,an⟩ =>
      ⟨(M.laws.power_spec _ _).mpr (fun x xa => M.omega_ord.1 _ nw _ (an _ xa)),n,nw,an⟩⟩
  obtain ⟨R,r⟩ := M.relate M.omega B (M.env B)
    (fun s => M.sub (s 1) (s 0)) (by sets16410)
  change M.Rel M.omega B R (fun n a => M.sub a n) at r
  refine ⟨B,cover_bound (r := R) ⟨M.omega_card,.inl rfl⟩ (M.refl_bound _) ?_ ?_,read⟩
  · intro a aa
    obtain ⟨n,nw,an⟩ := (read _).mp aa
    exact ⟨n,nw,(r.2 _ _ nw aa).mpr an⟩
  · intro n nw X x
    obtain ⟨d,dw,eq⟩ := finite_digits nw
    have sub : M.sub X (M.power n) := fun a ax => (M.laws.power_spec _ _).mpr
      ((r.2 _ _ nw ((x _).mp ax).1).mp ((x _).mp ax).2)
    exact IU16410.ZFCModel.trans (sub_bound sub)
      (IU16410.ZFCModel.trans (small_of_equinum eq) (sub_bound (M.omega_ord.1 _ dw)))

theorem actual_weak_stage_keys_countable (M : ZFCModel.{0}) :
    ∃ I, M.AtMost I M.omega ∧ ∀ x, M.mem x I ↔
      ∃ j n z a, WeakStageKey M x j n z a ∧ M.mem j M.omega ∧ M.mem n M.omega ∧
        M.sub z n ∧ M.sub a n := by
  obtain ⟨B,bCount,b⟩ := actual_finite_bit_stock_countable M
  obtain ⟨P,p⟩ := M.cartesian B B
  obtain ⟨Q,q⟩ := M.cartesian M.omega P
  obtain ⟨W,w⟩ := M.cartesian M.omega Q
  obtain ⟨T,t⟩ := M.cartesian M.omega M.omega
  have omega : M.InfiniteCard M.omega := ⟨M.omega_card,.inl rfl⟩
  have pp := IU16410.ZFCModel.trans (product_bound p t bCount bCount) (square omega t)
  have qq := IU16410.ZFCModel.trans (product_bound q t (M.refl_bound _) pp) (square omega t)
  have ww := IU16410.ZFCModel.trans (product_bound w t (M.refl_bound _) qq) (square omega t)
  obtain ⟨I,i⟩ := M.cut W (M.env M.omega)
    (fun q => ∃ j n z a, WeakStageKey M (q 0) j n z a ∧ M.mem j (q 1) ∧
      M.mem n (q 1) ∧ M.sub z n ∧ M.sub a n) (by unfold WeakStageKey; sets16410)
  change ∀ x, M.mem x I ↔ M.mem x W ∧ ∃ j n z a,
    WeakStageKey M x j n z a ∧ M.mem j M.omega ∧ M.mem n M.omega ∧
      M.sub z n ∧ M.sub a n at i
  refine ⟨I,IU16410.ZFCModel.trans (sub_bound (fun _ h => ((i _).mp h).1)) ww,fun x => ?_⟩
  refine (i x).trans ⟨And.right,?_⟩
  rintro ⟨j,n,z,a,⟨_,_,rfl,rfl,rfl⟩,jw,nw,zs,as'⟩
  exact ⟨(w _).mpr ⟨_,_,jw,(q _).mpr ⟨_,_,nw,(p _).mpr
    ⟨_,_,(b _).mpr ⟨_,nw,zs⟩,(b _).mpr ⟨_,nw,as'⟩,rfl⟩,rfl⟩,rfl⟩,
    _,_,_,_,⟨_,_,rfl,rfl,rfl⟩,jw,nw,zs,as'⟩

end IU13B1.NativeProjection
