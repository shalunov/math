import LocalRoster1639

/-! Extending an equality-preserving map on a dense subgroup to all
sections, with the same equality on every Boolean subcondition. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups IU.Root.Ch17.JointGroups.Boundary
open scoped commutatorElement
open EastonBV EastonBV.Name IU1632 EastonGround IU.Model1636
namespace IU1639.NamedGroup.Successive
open Middle
variable {B : Type} [CompleteBooleanAlgebra B] {p q r : B} {κ μ : Cardinal.{0}}
variable {C : Type} [CommGroup C] {G H : Type} [Group G] [Group H]
    {m n : ℕ}

variable {I : Type} {L : Fiber μ B}

theorem refine_sup {f : I → B} (h : p ≤ ⨆ i, f i) (hp : ⊥ < p) :
    ∃ i, ⊥ < p ⊓ f i := by
  by_contra! he
  exact hp.not_ge (split_join h fun i s hs hi => (le_inf hs hi).trans_eq (not_ne_iff.mp (mt bot_lt_iff_ne_bot.mpr (he i))))

theorem glue (hl : L.p = ⊤) (w : I → B) (hw : ⊤ ≤ ⨆ i, w i)
    (t : I → L.Point) (hc : ∀ i j, w i ⊓ w j ≤ L.congruence.eq (t i) (t j)) :
    ∃ z : L.Point, ∀ i, w i ≤ L.congruence.eq z (t i) := by
  obtain ⟨x,hx⟩ := pick L (fun q y => ∃ i, q ≤ w i ∧ y = t i)
    (by rintro _ _ _ h ⟨i,hi,e⟩;exact ⟨i,h.trans hi,e⟩)
  have hz := hx ⊤ hl.ge (by
    intro q hq _
    obtain ⟨i,hi⟩ := refine_sup (le_top.trans hw) hq
    exact ⟨_,hi,inf_le_left,t i,i,inf_le_right,rfl⟩)
  refine ⟨x,fun i => by_pieces fun q hq hqi => ?_⟩
  obtain ⟨s,hs,he,_,⟨j,hj,rfl⟩,he'⟩ := hz _ hq le_top
  exact ⟨_,hs,he,joinEq he' ((le_inf hj (he.trans hqi)).trans (hc j i))⟩

theorem mix_index (hl : L.p = ⊤) (a : Index B I) (t : I → L.Point) :
    ∃ z, ∀ i, a.piece i ≤ L.congruence.eq z (t i) := by
  apply glue hl a.piece a.total.ge
  intro i j
  by_cases hij : i = j
  · subst j
    exact same _ _
  exact (disjoint_iff_inf_le.mp (a.apart hij)).trans bot_le

theorem extend_dense {D : EqValue B G} (hl : L.p = ⊤) (S : Subgroup G)
    (hs : ∀ x, ⊤ ≤ ⨆ y : S, D.eq x y.val)
    (e : S →* L.Point) (he : ∀ a b : S, L.congruence.eq (e a) (e b) = D.eq a.val b.val) :
    ∃ g : G →* L.Point, ∀ x y, L.congruence.eq (g x) (g y) = D.eq x y := by
  choose f hf using fun x => glue hl (fun a : S => D.eq x a.val) (hs x) e
    (fun i j => (joinEq (flipEq (inf_le_left : D.eq x i.val ⊓ D.eq x j.val ≤ _))
      inf_le_right).trans_eq (he i j).symm)
  have hm (x y : G) : f (x*y) = f x * f y := by
    apply (L.eq_iff _ _).mp
    refine split_join (le_top.trans (hs x)) fun i _ _ hi =>
      split_join (le_top.trans (hs y)) fun j _ hj hy => ?_
    have h := (mulEq (hj.trans hi) hy).trans (hf (x*y) (i*j))
    rw [map_mul] at h
    exact joinEq h (flipEq (mulEq ((hj.trans hi).trans (hf _ _)) (hy.trans (hf _ _))))
  refine ⟨MonoidHom.mk' f hm,fun x y => ?_⟩
  change L.congruence.eq (f x) (f y) = _
  apply le_antisymm
  · refine split_join (le_top.trans (hs x)) fun i _ h hi =>
      split_join (le_top.trans (hs y)) fun j _ hj hy => ?_
    have h' := joinEq (flipEq ((hj.trans hi).trans (hf _ _)))
      (joinEq (hj.trans h) (hy.trans (hf _ _)))
    rw [he] at h'
    exact joinEq (hj.trans hi) (joinEq h' (flipEq hy))
  refine split_join (le_top.trans (hs x)) fun i _ h hi => ?_
  exact joinEq (hi.trans (hf _ _)) (flipEq ((joinEq (flipEq h) hi).trans (hf _ _)))

theorem expand {D : EqValue B G} (S : Subgroup G) (sz : #S ≤ κ)
    (hs : ∀ x, ⊤ ≤ ⨆ y : S, D.eq x y.val) :
    let U := Roster.make (pullEq D S.subtype) sz
    ∃ g : G →* (fib U ⊤).Point, ∀ x y, (fib U ⊤).congruence.eq (g x) (g y) = D.eq x y := by
  intro U
  apply extend_dense rfl S hs (pointHom U ⊤)
  intro a b
  exact le_antisymm ((pt_iff U le_top _ _).mp le_rfl) ((pt_iff U le_top _ _).mpr le_rfl)

end IU1639.NamedGroup.Successive
