import IU1635Iteration
import JointGroupsOliveAddressedExact

/-! The ground instance of the §16.3.5 guessing assertion used in §16.3.6.
The ordinal enumeration is the one in the public interval ladder system. -/

set_option autoImplicit false
open scoped Cardinal Classical
open Order EastonGround EastonBV EastonBV.Name
open DeltaCount (Stage)
open IU.Root.Ch17.JointGroups

universe u
namespace IU.Model1636
variable {Λ ν : Cardinal.{u}} {P : Type u} [Preorder P]

/-- A constant Boolean indicator for a ground club satisfies both clauses
of the owner's club predicate with full truth value. -/
theorem ground_club_value (P : Type u) [Preorder P] {X : Type u} [LinearOrder X]
    [NoMaxOrder X] {C : Set X} (hC : IsClub C) :
    LockedRows.clubValue (fun y => if y ∈ C then (⊤ : PosetRO P) else ⊥) = ⊤ := by
  apply top_unique
  refine le_inf (le_iInf fun a => ?_) (le_iInf fun z => ?_)
  · obtain ⟨b, hab⟩ := exists_gt a
    obtain ⟨y, hy, hby⟩ := hC.isCofinal b
    exact le_iSup_of_le ⟨y, hab.trans_le hby⟩ (ite_eq_left hy).ge
  · rw [top_le_iff, himp_eq_top_iff]
    by_cases hz : z.val ∈ C
    · exact le_top.trans_eq (ite_eq_left hz).symm
    have hgap : ∃ a : Set.Iio z.val, ∀ y : {y : X // a.val < y ∧ y < z.val}, y.val ∉ C := by
      by_contra h
      have hb (a : X) (ha : a < z.val) : ∃ y ∈ C, a < y ∧ y < z.val := by
        by_contra h'
        exact h ⟨⟨a, ha⟩, fun y hy => h' ⟨y.val, hy, y.property⟩⟩
      obtain ⟨a, ha⟩ := not_isMin_iff.mp z.property.not_isMin
      obtain ⟨y, hy, _, hyz⟩ := hb a ha
      apply hz
      apply hC.isLUB_mem (t := C ∩ Set.Iio z.val) Set.inter_subset_left ⟨y, hy, hyz⟩
      refine ⟨fun _ ht => le_of_lt ht.2, ?_⟩
      intro b hbound
      by_contra! hlt
      obtain ⟨w, hw, hbw, hwz⟩ := hb b hlt
      exact hbw.not_ge (hbound ⟨hw, hwz⟩)
    obtain ⟨a, ha⟩ := hgap
    refine le_trans (iInf_le _ a) (iSup_le fun y => ?_)
    exact (ite_eq_right (ha y)).trans_le bot_le

/-- The stage order embeds as an initial segment of the actual ordinals. -/
theorem stage_limit_to_ordinal {x : Stage Λ} (hx : IsSuccLimit x) :
    IsSuccLimit (x : Ordinal.{u}) := by
  let i : Set.Iio Λ.ord <i Ordinal.{u} := PrincipalSeg.ofElement (· < ·) Λ.ord
  exact i.map_isSuccLimit (Ordinal.ToType.mk.symm.toInitialSeg.map_isSuccLimit hx)

/-- Enumerate the owner's family and test it on a pure ground club name.
Since the forcing has a condition, some ladder has a nonzero membership
meet. Every one of its ground points must therefore belong to the club. -/
theorem ground_guess_enumerated [Nonempty P] {D : Set (Stage ν → Stage Λ)}
    (h : IU1635.Guesses P Λ ν D) :
    ∃ L : IntervalLadderSystem Λ ν, ∃ e : Stage Λ ≃ D, ∀ i, L.ladder i = (e i).val := by
  obtain ⟨hsize, hl, hg⟩ := h
  obtain ⟨e⟩ := Cardinal.eq.mp ((Cardinal.mk_ord_toType Λ).trans hsize.symm)
  refine ⟨⟨fun i => (e i).val, fun i => (hl (e i).property).1,
    fun i j => stage_limit_to_ordinal ((hl (e i).property).2 j), ?_⟩, e, fun _ => rfl⟩
  intro C hC
  simp only [Set.range_subset_iff]
  by_contra hmiss
  -- A missing point on the ladder at each index ensures a limit ordinal
  -- below Λ whenever there is an index, even at degenerate cardinal bounds.
  have bad (i : Stage Λ) : ∃ j, (e i).val j ∉ C :=
    not_forall.mp (fun hall => hmiss ⟨i, hall⟩)
  have : NoMaxOrder (Stage Λ) := by
    constructor
    intro i
    obtain ⟨j, _⟩ := bad i
    have hlim := stage_limit_to_ordinal ((hl (e i).property).2 j)
    have hinf : ℵ₀ ≤ Λ := Cardinal.ord_le_ord.mp (by
      rw [Cardinal.ord_aleph0]
      exact (Ordinal.omega0_le_of_isSuccLimit hlim).trans ((e i).val j).toOrd.property.le)
    exact (Cardinal.noMaxOrder hinf).exists_gt i
  let f := fun z : Stage Λ => if z ∈ C then (⊤ : PosetRO P) else ⊥
  let W : Name (PosetRO P) := .sup (Stage Λ) (fun z => check (ordLabel Λ.ord z)) f
  have hread : (fun z => mem (check (ordLabel Λ.ord z)) W) = f :=
    funext (ground_indicator_read _ (ordLabel_inj _) f)
  have hguess : LockedRows.clubValue f ≤ ⨆ s : D, ⨅ i, f (s.val i) := by
    rw [← hread]
    exact hg W
  obtain ⟨p⟩ := ‹Nonempty P›
  have hp : condition p ≤ LockedRows.clubValue f :=
    le_top.trans_eq (ground_club_value P hC).symm
  obtain ⟨q, _, s, hs⟩ := condition_choose (hp.trans hguess)
  obtain ⟨i, rfl⟩ := e.surjective s
  obtain ⟨j, hj⟩ := bad i
  have hq : condition q ≤ f ((e i).val j) := hs.trans (iInf_le _ j)
  exact roSet_bot q ((condition_le_iff _ _).mp (hq.trans_eq (ite_eq_right hj)))

theorem ground_guess [Nonempty P] {D : Set (Stage ν → Stage Λ)}
    (h : IU1635.Guesses P Λ ν D) : Nonempty (IntervalLadderSystem Λ ν) := by
  obtain ⟨L, _⟩ := ground_guess_enumerated h
  exact ⟨L⟩

#print axioms ground_guess_enumerated
#print axioms ground_club_value
#print axioms stage_limit_to_ordinal
#print axioms ground_guess
end IU.Model1636
