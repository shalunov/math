import MixPoints1639

/-! Cutting to a condition and representing arbitrary sections locally by labels. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups IU.Root.Ch17.JointGroups.Boundary
open scoped commutatorElement
open EastonBV EastonBV.Name IU1632
namespace IU1639.NamedGroup.Middle
universe u
variable {κ : Cardinal.{u}} {B : Type u} [CompleteBooleanAlgebra B] {p q r : B}

theorem cut (K : Fiber κ B) (p : B) (x : K.Point) :
    ∃ y, p ≤ K.congruence.eq y x ∧ pᶜ ≤ K.congruence.eq y 1 := by
  let P (s : B) (y : K.Point) := (s ≤ p ∧ y = x) ∨ (s ≤ pᶜ ∧ y = 1)
  obtain ⟨y,hy⟩ := pick K P (fun u h =>
    h.imp (fun e => ⟨u.trans e.1,e.2⟩) (fun e => ⟨u.trans e.1,e.2⟩))
  have h := hy K.p le_rfl (by
    intro q hq _
    by_cases hv : q ≤ p
    · exact ⟨q,hq,le_rfl,x,Or.inl ⟨hv,rfl⟩⟩
    exact ⟨_,positive_difference hv,inf_le_left,1,Or.inr ⟨inf_le_right,rfl⟩⟩)
  refine ⟨y,le_iInf fun i => over fun q hq hi => ?_,le_iInf fun i => over fun q hq hi => ?_⟩
  · refine by_pieces fun s hs hsq => ?_
    obtain ⟨u,hu,hus,z,(⟨_,rfl⟩|⟨hz,_⟩),he⟩ := h _ hs (hsq.trans (hi.trans (y.small _)))
    · exact ⟨_,hu,hus,K.transports he (hus.trans (hsq.trans hi))⟩
    exact (hu.not_ge ((le_inf (hus.trans (hsq.trans hq)) hz).trans_eq inf_compl_eq_bot)).elim
  refine by_pieces fun s hs hsq => ?_
  obtain ⟨u,hu,hus,z,(⟨hz,_⟩|⟨_,rfl⟩),he⟩ := h _ hs (hsq.trans (hi.trans (y.small _)))
  · exact (hu.not_ge ((le_inf hz (hus.trans (hsq.trans hq))).trans_eq inf_compl_eq_bot)).elim
  exact ⟨_,hu,hus,K.transports he (hus.trans (hsq.trans hi))⟩

theorem merge {a b c : B} (h : a ≤ c) (g : aᶜ ≤ c) : b ≤ c :=
  le_top.trans ((sup_compl_eq_top (x := a)).ge.trans (sup_le h g))

variable {G : Type u} [Group G]

theorem cases_pt (U : Roster κ B G) (x : (fib U ⊤).Point)
    (h : ∀ s, s ≤ p → ∀ a : G, s ≤ (fib U ⊤).congruence.eq x (pointHom U ⊤ a) → s ≤ r) :
    p ≤ r := by
  refine x.decide le_top fun i _ hs hi => h _ hs (U.l i) ?_
  exact Fiber.common hi (le_inf le_top (U.canonical (hi.trans (x.typed i))))

theorem commute_pt (U : Roster κ B G) (hc : ∀ a b, ⊤ ≤ U.D.eq (a*b) (b*a))
    (x y : (fib U ⊤).Point) : x*y=y*x := by
  apply ((fib U ⊤).eq_iff _ _).mp
  refine cases_pt U x fun _ _ a ha => cases_pt U y fun _ hs b hb => ?_
  refine joinEq (mulEq (hs.trans ha) hb) (joinEq ?_ (flipEq (mulEq hb (hs.trans ha))))
  rw [← map_mul,← map_mul]
  exact (pt_iff U le_top _ _).mpr (le_top.trans (hc a b))

end IU1639.NamedGroup.Middle
