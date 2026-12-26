import IU1635Comparison
/-! Successively omit the earlier bits in the preparation. In the full
order one named subset can agree on a nonzero value with at most Λ
members of this separated list. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
universe u
namespace IU1635
open Cardinal Order Set Ordinal EastonGround EastonBV EastonBV.Name LockedRows
open DeltaCount (Stage)
variable {Λ θ ν : Cardinal.{u}}
open ShelahActual
local notation "V" => Stage (succ ν)
local notation "T" => Stage θ
local notation "P" => Prep θ ν
local notation "B" => PosetRO P
local notation "Atom" => ExactAtom V
namespace Gates
variable {g : Gates θ ν}


theorem separated {κ : Cardinal.{u}} (hp : PowerEq P κ θ) :
    ∃ W : T → Stage κ → B, ∀ i j, i < j → sameBits P (W j) (W i) = ⊥ := by
  classical
  have step (j : T) (past : ∀ i : T, i < j → Stage κ → B) :
      ∃ w, ∀ i (h : i < j), sameBits P w (past i h) = ⊥ := by
    obtain ⟨e⟩ := Cardinal.eq.mp (mk_ord_toType #(Iio j))
    obtain ⟨w,hw⟩ := hp.2 _ (DeltaCount.stage_initial_small j)
      (fun z => past (e z).val (e z).property)
    refine ⟨w, fun i h => ?_⟩
    obtain ⟨z,hz⟩ := e.surjective ⟨i,h⟩
    exact (congrArg (fun r : Iio j => sameBits P w (past r.val r.property)) hz).symm.trans (hw z)
  let W := wellFounded_lt.fix (fun j past => (step j past).choose)
  refine ⟨W,fun i j h => ?_⟩
  rw [show W j = (step j (fun k _ => W k)).choose from WellFounded.fix_eq _ _ _]
  exact (step j (fun k _ => W k)).choose_spec i h

local notation "C" => PosetRO g.Full
theorem reflect (s : g.Full) (a b : B)
    (he : condition s ⊓ (g.head univ).prepPull a ≤ (g.head univ).prepPull b) :
    condition s.val.1 ⊓ a ≤ b := by
  apply le_of_positive_dense
  intro p hp
  obtain ⟨h,h'⟩ := (roSet_inf _ _ _).mp hp
  obtain ⟨q,hq,hs⟩ := (lower_mem_double _ _).mp h p le_rfl
  obtain ⟨r,hr,hr'⟩ := reduce_prep s hs
  have eq : ((g.head univ).read r).1 = q := hr'
  have ha : condition ((g.head univ).read r).1 ≤ a := eq ▸
    (condition_mono hq).trans ((condition_le_iff _ _).mpr h')
  have hb := ((g.head univ).prepPull_forces b r).mp
    ((le_inf (condition_mono hr) (((g.head univ).prepPull_forces a r).mpr ha)).trans he)
  exact ⟨q,hq,(condition_le_iff _ _).mp (eq ▸ hb)⟩

theorem power (h : Hyp (succ ν) θ ν) (cc : g.CC) {κ : Cardinal.{u}} (hk : κ ≤ succ ν)
    (hp : PowerEq P κ θ) : PowerEq g.Full κ θ := by
  classical
  have hc := combined_cc h cc
  refine ⟨power_upper h (full_bound g h) hc hk,?_⟩
  intro μ hm H
  obtain ⟨W,hw⟩ := separated hp
  let Y (i : T) (x : Stage κ) := (g.head univ).prepPull (W i x)
  let D (j : Stage μ) (i : T) := sameBits g.Full (Y i) (H j)
  have hd (j : Stage μ) (i k : T) (hi : i < k) : Disjoint (D j i) (D j k) := by
    apply disjoint_iff_inf_le.mpr
    intro s hs
    have hs' : condition s ≤ D j i ⊓ D j k := (condition_le_iff _ _).mpr hs
    apply (no_bottom s.val.1 _).elim
    rw [← hw i k hi]
    refine le_iInf fun x => (equivBool_context ..).mpr ?_
    have ei := (equivBool_context ..).mp (show condition s ≤ biimp (Y i x) (H j x) from
      hs'.trans (inf_le_left.trans (iInf_le _ x)))
    have ek := (equivBool_context ..).mp (show condition s ≤ biimp (Y k x) (H j x) from
      hs'.trans (inf_le_right.trans (iInf_le _ x)))
    exact le_antisymm (le_inf inf_le_left (reflect s _ _ ((ek.trans ei.symm).trans_le inf_le_right)))
      (le_inf inf_le_left (reflect s _ _ ((ei.trans ek.symm).trans_le inf_le_right)))
  let S (j : Stage μ) := {i : T | D j i ≠ ⊥}
  have hs (j : Stage μ) : #(S j) ≤ succ ν := by
    let f (i : S j) := D j i.val
    have hdis {i k : S j} (ne : i ≠ k) : Disjoint (f i) (f k) :=
      (lt_or_gt_of_ne ne).elim (fun hv => hd _ _ _ hv) (fun hv => (hd _ _ _ hv).symm)
    have hinj : Function.Injective f := by
      intro i k he
      by_contra hn
      have hdd := hdis hn
      rw [← he, disjoint_self] at hdd
      exact i.property hdd
    have heq := mk_range_eq_of_injective hinj
    simp only [Cardinal.lift_id] at heq
    rw [← heq]
    apply lt_succ_iff.mp
    apply ro_cc hc
    · rintro ⟨i,hi⟩
      exact i.property hi
    · rintro _ ⟨i,rfl⟩ _ ⟨k,rfl⟩ ne
      exact hdis (fun e => ne (congrArg _ e))
  have hsm : #(⋃ j, S j) < θ := (union_bound (h.omega.trans (le_max_right μ _))
    ((mk_ord_toType _).trans_le (le_max_left _ _)) (fun j => (hs j).trans
      (le_max_right _ _))).trans_lt (max_lt hm h.large)
  obtain ⟨i,hi⟩ := fresh (hsm.trans_eq (mk_ord_toType _).symm)
  exact ⟨Y i,fun j => Classical.byContradiction fun ne => hi (mem_iUnion.mpr ⟨j,ne⟩)⟩

theorem powers (h : Hyp (succ ν) θ ν) (cc : g.CC) :
    Powers g.Full (succ ν) θ ν :=
  ⟨power h cc h.nu.le (prep_powers h).1,power h cc le_rfl (prep_powers h).2⟩

end Gates
end IU1635
