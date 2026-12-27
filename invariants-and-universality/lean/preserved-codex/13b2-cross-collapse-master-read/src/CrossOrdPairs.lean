import CrossFactors
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.Cross
variable {M V : ZFCModel.{0}}

variable {P L T D Q R a p q x y b t u : M.obj} {G : Set M.obj}

theorem ordinal_zero (w : WellFounded M.mem) (o : M.Ordinal x) (h : M.mem y x) :
    M.mem M.empty x := by
  induction x using w.induction generalizing y with
  | _ x ih =>
    by_cases k : ∃ z, M.mem z y
    · obtain ⟨z,hz⟩ := k
      exact o.1 _ h _ (ih _ h (ord_mem o h) hz)
    have e := M.laws.ext y M.empty (fun t => ⟨fun b => (k ⟨_,b⟩).elim,
      fun b => (M.laws.empty_spec t b).elim⟩)
    exact e ▸ h

theorem pair_count (M : ZFCModel.{0}) (x y : M.obj) : Count M (M.pair x y) := by
  obtain ⟨B,c,b⟩ := count_union (single_count M x) (single_count M y)
  apply trans (sub_bound _) c
  intro z hz
  apply (b z).mpr
  exact ((M.laws.pair_spec _ _ _).mp hz).imp
    (fun k => (M.laws.pair_spec _ _ _).mpr (.inl k))
    (fun k => (M.laws.pair_spec _ _ _).mpr (.inl k))

namespace Elementary
variable (e : Elementary M V) (w : WellFounded V.mem)
theorem unfolds (d : M.Ordinal x → x = M.empty) (z : ZFSet.{0}) :
    z ∈ e.ordinalImage w x ↔ ∃ y, M.mem y x ∧ e.ordinalImage w y = z := by
  by_cases l : M.Ordinal x
  · rw [e.ordinal_fixed w l,d l,e.zero,members]
    exact ⟨fun ⟨_,h,_⟩ => (V.laws.empty_spec _ h).elim,fun ⟨_,h,_⟩ => (M.laws.empty_spec _ h).elim⟩
  rw [ordinalImage,WellFounded.fix_eq,ite_eq_right l,ZFSet.mem_range]
  exact ⟨fun ⟨y,r⟩ => ⟨_,y.property,r⟩,fun ⟨y,h,r⟩ => ⟨⟨y,h⟩,r⟩⟩

theorem on_pair (x y : M.obj) :
    e.ordinalImage w (M.pair x y) = ({e.ordinalImage w x,e.ordinalImage w y} : ZFSet.{0}) := by
  by_cases o : M.Ordinal (M.pair x y)
  · have h := hc_transitive (e.founded w) (pair_count M x y) o
    rw [e.agree_hc w h,e.agree_hc w (hc_sub h (o.1 x ((M.laws.pair_spec _ _ _).mpr (.inl rfl)))),
      e.agree_hc w (hc_sub h (o.1 y ((M.laws.pair_spec _ _ _).mpr (.inr rfl)))),pair]
  apply ZFSet.ext
  intro z
  rw [e.unfolds w (fun k => (o k).elim),ZFSet.mem_pair]
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ((M.laws.pair_spec _ _ _).mp ht).imp (congrArg _) (congrArg _)
  · rintro (rfl|rfl)
    · exact ⟨_,(M.laws.pair_spec _ _ _).mpr (.inl rfl),rfl⟩
    · exact ⟨_,(M.laws.pair_spec _ _ _).mpr (.inr rfl),rfl⟩

theorem on_ordered (x y : M.obj) :
    e.ordinalImage w (M.ordered x y) = ZFSet.pair (e.ordinalImage w x) (e.ordinalImage w y) := by
  change e.ordinalImage w (M.pair (M.pair x x) (M.pair x y)) = _
  rw [e.on_pair,e.on_pair,e.on_pair,ZFSet.pair_eq_singleton]
  rfl
end Elementary

end IU13B2.Dyadic.Cross
