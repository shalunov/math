import SiteLadders
import ActualSecondSignedDTwo

/-! Limits in the public GroundScale, including its cofinal endpoint. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace ClosedSites
open Set Cardinal Ordinal Order Filter
open scoped Classical

open SparseSpectrum
variable {κ : Cardinal.{u}} {α i : Ordinal.{u}} {A : GroundScale κ 0}

def cutSize (ν : Index κ → Cardinal.{u}) (i : Ordinal.{u}) : Cardinal.{u} :=
  ⨆ j : {j : Index κ // position j < i}, ν j.val

theorem above_iff {ν : Index κ → Cardinal.{u}} {b : Cardinal.{u}} :
    b < cutSize ν i ↔ ∃ j, position j < i ∧ b < ν j := by
  rw [cutSize,lt_ciSup_iff' Cardinal.bddAbove_of_small]
  exact ⟨fun ⟨j,h⟩ => ⟨j.val,j.property,h⟩,fun ⟨j,h,k⟩ => ⟨⟨j,h⟩,k⟩⟩

theorem to_cutSize {ν : Index κ → Cardinal.{u}} {j : Index κ} (hj : position j < i) :
    ν j ≤ cutSize ν i :=
  le_ciSup Cardinal.bddAbove_of_small (⟨j,hj⟩ : {j : Index κ // position j < i})

theorem agrees (ν : Index κ → Cardinal.{u}) (k : Index κ) :
    cutSize ν (position k) = cutSup ν k := by
  refine le_antisymm (ciSup_le' fun j => ?_) (ciSup_le' fun j => ?_)
  · exact le_ciSup Cardinal.bddAbove_of_small
      (⟨j.val,position_mono.lt_iff_lt.mp j.property⟩ : Iio k)
  · exact to_cutSize (position_mono j.property)

theorem terminal (A : GroundScale κ 0) : cutSize A.ν κ.ord.cof.ord = κ := by
  refine le_antisymm (ciSup_le' fun j => (A.below j.val).le) ?_
  by_contra! h
  obtain ⟨j,hj⟩ := A.cofinal _ h
  exact hj.not_ge (to_cutSize (position_bound j))

theorem gap_size (A : GroundScale κ 0) {j k : Index κ} (h : position j < position k) :
    succ (succ (A.ν j)) < A.ν k :=
  spacing_all_lt wellFounded_lt A.spacing (position_mono.lt_iff_lt.mp h)

theorem next_below (A : GroundScale κ 0) (hi : i ≤ κ.ord.cof.ord) (hl : IsSuccLimit i)
    (j : Index κ) : succ (A.ν j) < cutSize A.ν i ↔ position j < i := by
  constructor
  · intro h
    obtain ⟨k,hk,lt⟩ := above_iff.mp h
    by_contra! le
    have gt := gap_size A (hk.trans_le le)
    exact gt.not_ge (((le_succ _).trans lt.le).trans ((le_succ _).trans (le_succ _)))
  · intro h
    obtain ⟨k,e⟩ := coordinate ((hl.succ_lt h).trans_le hi)
    exact above_iff.mpr ⟨k,e.trans_lt (hl.succ_lt h),
      (lt_succ _).trans (gap_size A ((lt_succ _).trans_eq e.symm))⟩

theorem first_exists (hi : i ≤ κ.ord.cof.ord) (hl : IsSuccLimit i) :
    ∃ j : Index κ, (∀ k, j ≤ k) ∧ position j < i := by
  obtain ⟨j,e⟩ := coordinate (hl.pos.trans_le hi)
  exact ⟨j,fun k => position_mono.le_iff_le.mp (e.trans_le bot_le),e.trans_lt hl.pos⟩

theorem cofinality_bound (A : GroundScale κ 0) (hi : i ≤ κ.ord.cof.ord)
    (hl : IsSuccLimit i) : (cutSize A.ν i).ord.cof ≤ κ.ord.cof := by
  have small : #{j : Index κ // position j < i} ≤ κ.ord.cof :=
    (Cardinal.mk_subtype_le _).trans_eq (mk_ord_toType _)
  by_contra! h
  have absurd : cutSize A.ν i < cutSize A.ν i :=
    Cardinal.iSup_lt_of_lt_cof_ord (small.trans_lt h) fun j =>
      (lt_succ _).trans ((next_below A hi hl j.val).mpr j.property)
  exact lt_irrefl _ absurd

theorem threshold (hα : κ = ℵ_ α)
    (large : ∀ j, (∀ k, j ≤ k) → α.card < A.ν j)
    (hi : i ≤ κ.ord.cof.ord) (hl : IsSuccLimit i) :
    (cutSize A.ν i).IsSingular ∧
    (∃ β, cutSize A.ν i = ℵ_ β ∧ β ≤ α ∧ β.card ≤ α.card ∧ α.card < cutSize A.ν i) ∧
    ℵ_ (cutSize A.ν i).ord ≠ cutSize A.ν i := by
  obtain ⟨j,hj,hji⟩ := first_exists hi hl
  have lo := to_cutSize (ν := A.ν) hji
  have inf := (A.regular j).aleph0_le.trans lo
  have wide := (large j hj).trans_le lo
  have upper : cutSize A.ν i ≤ ℵ_ α := (ciSup_le' fun k =>
    (A.below k.val).le : cutSize A.ν i ≤ κ).trans_eq hα
  obtain ⟨β,hβ⟩ := mem_range_aleph_iff.mpr inf
  have ordLe := aleph_le_aleph.mp (hβ.trans_le upper)
  refine ⟨⟨inf,((cofinality_bound A hi hl).trans_lt ((A.width j).trans_le lo)).ne⟩,
    ⟨β,hβ.symm,ordLe,Ordinal.card_le_card ordLe,wide⟩,?_⟩
  exact (upper.trans_lt (aleph_lt_aleph.mpr (Cardinal.lt_ord.mpr wide))).ne'

theorem scale_choice (hκ : κ.IsSingular) (hα : κ = ℵ_ α) (hn : ℵ_ κ.ord ≠ κ) :
    Nonempty (GroundScale κ α.card) := by
  apply Nonempty.intro
  apply GroundScale.of_singular hκ
  exact Cardinal.lt_ord.mp (aleph_lt_aleph.mp
    (hα.symm.trans_lt ((le_aleph_ord κ).lt_of_ne hn.symm)))

end ClosedSites
end
