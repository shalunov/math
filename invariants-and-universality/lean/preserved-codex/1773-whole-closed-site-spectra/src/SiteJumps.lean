import SiteRow

/-! Successor table and selected-site cofinality in the membership model. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1600000
noncomputable section
universe u
namespace ClosedSites.Model
open ZFSet Set Order IUActualGroundForcing MixedBV.Ground
open scoped Classical
variable {δ : Ordinal.{u}}
open MixedBV.Ground.Relative
variable {M N D L V S T E J r s : ZFSet.{u}}

namespace Row
variable (H : Row N δ L V) {A : Set δ.ToType}
  (tab : Table N (ord δ) L V (siteSet A) T E J)

def tau (j : δ.ToType) : ZFSet.{u} :=
  (tab.tau.2.1.2 _ (listed δ j)).choose

theorem tau_edge (j : δ.ToType) : pair (ord (position j)) (tau tab j) ∈ T :=
  (tab.tau.2.1.2 _ (listed δ j)).choose_spec.1

theorem tau_inside (j : δ.ToType) : tau tab j ∈ L :=
  (pair_mem_prod.mp (tab.tau.2.1.1 (tau_edge tab j))).2

theorem tau_next (j : δ.ToType) : Next N (H.value j) (tau tab j) :=
  (tab.tau.2.2 _ (listed δ j) _ (H.inside j) (H.edge j) _ (tau_inside tab j)).mp (tau_edge tab j)

theorem selected_iff (y : ZFSet.{u}) : y ∈ J ↔ ∃ j ∈ A, y = tau tab j := by
  rw [tab.selected.2]
  constructor
  · rintro ⟨x,_,hx,e⟩
    obtain ⟨j,hj,rfl⟩ := site_element.mp hx
    exact ⟨j,hj,(tab.tau.2.1.2 _ (listed δ j)).unique e (tau_edge tab j)⟩
  · rintro ⟨j,hj,rfl⟩
    exact ⟨_,listed δ j,(site_decode A j).mpr hj,tau_edge tab j⟩

include H

theorem jump_gap {j k : δ.ToType} (lt : position j < position k) :
    tau tab j ∈ H.value k := by
  obtain ⟨s,hs,_,_,next,_⟩ := (H.scale.2 _ (listed δ k) _ (H.inside k) (H.edge k)).1
    _ (order_code.mpr lt) _ (H.inside j) (H.edge j)
  have e := (tab.tau.2.2 _ (listed δ j) _ (H.inside j) (H.edge j) s
    (H.ordinal.1 _ (H.inside k) _ hs)).mpr next
  exact ((tab.tau.2.1.2 _ (listed δ j)).unique e (tau_edge tab j)) ▸ hs

theorem jump_cut (i : Iic δ) (lim : IsSuccLimit i.val) (j : δ.ToType) :
    tau tab j ∈ initialUnion L V i.val ↔ position j < i.val := by
  constructor
  · intro h
    obtain ⟨k,hk,lt⟩ := (H.cut_iff i.property _).mp h
    exact (H.up_iff.mp ((H.ordinal.sub (H.inside k)).1 _ lt _ (H.tau_next tab j).1)).trans hk
  · intro h
    obtain ⟨k,eq⟩ := coordinate ((lim.succ_lt h).trans_le i.property)
    exact (H.cut_iff i.property _).mpr ⟨k,eq.trans_lt (lim.succ_lt h),
      H.jump_gap tab ((lt_succ _).trans_eq eq.symm)⟩

include tab in
theorem cofinal_iff (i : Iic δ) (lim : IsSuccLimit i.val) :
    CofSelected J (initialUnion L V i.val) ↔ i ∈ accumulation A := by
  constructor
  · intro h
    refine reaches_iff.mpr ⟨lim.pos,?_⟩
    intro b hb
    obtain ⟨j,rfl⟩ := coordinate (hb.trans_le i.property)
    obtain ⟨y,hy,hj,e⟩ := h _ ((H.jump_cut tab i lim j).mpr hb)
    obtain ⟨k,hk,rfl⟩ := (selected_iff tab _).mp hj
    refine ⟨_,⟨k,hk,rfl⟩,?_,(H.jump_cut tab i lim k).mp hy⟩
    rcases lt_trichotomy (position j) (position k) with lt|eq|gt
    · exact lt
    · obtain rfl := position_mono.injective eq
      exact (mem_irrefl _ e).elim
    · exact (mem_asymm e ((H.tau_next tab j).2.1.1.1 _ (H.tau_next tab j).1 _
        (H.jump_gap tab gt))).elim
  · intro h x hx
    obtain ⟨j,hj,xj⟩ := (H.cut_iff i.property x).mp hx
    obtain ⟨_,⟨k,hk,rfl⟩,a,b⟩ := (reaches_iff.mp h).2 _ hj
    have xk := (H.ordinal.sub (H.inside k)).1 _ (H.up a) _ xj
    exact ⟨_,(H.jump_cut tab i lim k).mpr b,(selected_iff tab _).mpr ⟨k,hk,rfl⟩,
      (H.tau_next tab k).2.1.1.1 _ (H.tau_next tab k).1 _ xk⟩

end Row
end ClosedSites.Model
end
