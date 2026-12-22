module

public import Mathlib.SetTheory.Ordinal.Principal
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section

namespace InvariantsUniversality.RankCut
open Ordinal Set
open scoped Ordinal

theorem tail_lt_iff (a b j : Ordinal) (hj : j ≤ a) :
    a - j < b ↔ a < j + b :=
  Ordinal.sub_lt_of_le hj

/-- The exact least cut t(a,a), also for a beyond the countable ordinals. -/
theorem leading_cut_isLeast (a : Ordinal) (ha : a ≠ 0) :
    IsLeast {j : Ordinal | j ≤ a ∧ a < j + a} (ω ^ log ω a) := by
  have hw : ω ^ log ω a ≤ a := opow_log_le_self ω ha
  refine ⟨⟨hw,(tail_lt_iff a a _ hw).mp (sub_omega0_opow_log_lt ha)⟩,?_⟩
  intro j hj
  exact (isLeast_sub_lt_omega0_opow_log ha).2 ((tail_lt_iff a a j hj.1).mpr hj.2)

theorem leading_cut_iff (a j : Ordinal) (ha : a ≠ 0) (hj : j ≤ a) :
    a < j + a ↔ ω ^ log ω a ≤ j :=
  ⟨fun h => (leading_cut_isLeast a ha).2 ⟨hj,h⟩,fun h =>
    (leading_cut_isLeast a ha).1.2.trans_le (add_le_add_left h a)⟩

theorem full_proper_tails_iff_omega_power (a : Ordinal) (ha : a ≠ 0) :
    (∀ j < a, a - j = a) ↔ ∃ β : Ordinal, a = ω ^ β := by
  have he : (∀ j < a, a-j = a) ↔ ∀ j < a, j+a = a := by
    refine forall_congr' fun j => ?_
    refine imp_congr_right fun hj => ?_
    have h := Ordinal.add_sub_cancel_of_le hj.le
    exact ⟨fun h' => by rwa [h'] at h,fun h' => add_left_cancel (h.trans h'.symm)⟩
  rw [he,← isPrincipal_add_iff_add_left_eq_self,isPrincipal_add_iff_zero_or_omega0_opow,or_iff_right ha]
  exact exists_congr fun _ => eq_comm

theorem proper_split_of_not_omega_power (a : Ordinal) (ha : a ≠ 0)
    (hpow : ¬ ∃ β : Ordinal, a = ω ^ β) :
    ∃ j h : Ordinal, 0 < j ∧ j < a ∧ 0 < h ∧ h < a ∧ j+h = a := by
  have hp : ¬ IsPrincipal (· + ·) a := by
    rintro h
    obtain hz|⟨β,hβ⟩ := isPrincipal_add_iff_zero_or_omega0_opow.mp h
    · exact ha hz
    · exact hpow ⟨β,hβ.symm⟩
  obtain ⟨j,hj,h,hh,he⟩ := exists_lt_add_of_not_isPrincipal_add hp
  exact ⟨j,h,bot_lt_iff_ne_bot.mpr (by rintro rfl; exact hh.ne (by simpa using he)),hj,
    bot_lt_iff_ne_bot.mpr (by rintro rfl; exact hj.ne (by simpa using he)),hh,he⟩

end InvariantsUniversality.RankCut

namespace InvariantsUniversality.RankCut

open Set Function MeasureTheory

/-- Analytic-range promotion in the uniform-primeness proof. No symmetry
of the forbidden Borel set is needed. -/
theorem borel_hull_avoids_bad_square
    {P X : Type*} [MeasurableSpace P] [StandardBorelSpace P]
    [MeasurableSpace X] [StandardBorelSpace X]
    {f : P → X} (hf : Measurable f) {bad : Set (X × X)} (hb : MeasurableSet bad)
    (hSafe : ∀ p q, (f p,f q) ∉ bad) :
    ∃ U : Set X, MeasurableSet U ∧ range f ⊆ U ∧
      ∀ x ∈ U, ∀ y ∈ U, (x,y) ∉ bad := by
  let := upgradeStandardBorel X
  let V : Set (X × P) := {p | (p.1,f p.2) ∈ bad}
  have hV : MeasurableSet V :=
    hb.preimage (measurable_fst.prodMk (hf.comp measurable_snd))
  have hA : AnalyticSet (range f) := by
    simpa only [image_univ] using MeasurableSet.univ.analyticSet_image hf
  have hD : AnalyticSet (Prod.fst '' V) := hV.analyticSet_image measurable_fst
  have hAD : Disjoint (range f) (Prod.fst '' V) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨p,rfl⟩ ⟨⟨x,q⟩,hV',he⟩
    exact hSafe p q (show (f p,f q) ∈ bad from he ▸ hV')
  obtain ⟨B,hAB,hDB,hB⟩ := hA.measurablySeparable hD hAD
  let W : Set (X × X) := bad ∩ Prod.fst ⁻¹' B
  have hW : MeasurableSet W := hb.inter (hB.preimage measurable_fst)
  have hD' : AnalyticSet (Prod.snd '' W) := hW.analyticSet_image measurable_snd
  have hAD' : Disjoint (range f) (Prod.snd '' W) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨q,rfl⟩ ⟨⟨x,y⟩,⟨hxy,hx⟩,rfl⟩
    exact Set.disjoint_left.mp hDB ⟨(x,q),hxy,rfl⟩ hx
  obtain ⟨C,hAC,hDC,hC⟩ := hA.measurablySeparable hD' hAD'
  refine ⟨B ∩ C,hB.inter hC,fun x hx => ⟨hAB hx,hAC hx⟩,?_⟩
  intro x hx y hy hxy
  exact Set.disjoint_left.mp hDC ⟨(x,y),⟨hxy,hx.1⟩,rfl⟩ hy.2

end InvariantsUniversality.RankCut

namespace InvariantsUniversality.RankCut
open Set Function MeasureTheory

def BorelRel {X : Type*} [MeasurableSpace X] (E : Setoid X) : Prop :=
  MeasurableSet {p : X × X | E p.1 p.2}

def BorelReduction {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (E : Setoid X) (F : Setoid Y) (f : X → Y) : Prop :=
  Measurable f ∧ ∀ x y, E x y ↔ F (f x) (f y)

def UniformlyPrime {X : Type*} [MeasurableSpace X] (E : Setoid X) : Prop :=
  ∀ H : Setoid X, BorelRel H → (∀ x y, E x y → H x y) →
    (∃ a : X, ∃ r : X → X, BorelReduction E E r ∧ ∀ x, H a (r x)) ∨
    ∃ U : Set X, MeasurableSet U ∧ (∀ x ∈ U, ∀ y ∈ U, H x y ↔ E x y) ∧
      ∃ r : X → X, BorelReduction E E r ∧ range r ⊆ U

def HomCopyDichotomy {X : Type u} [MeasurableSpace X] (E : Setoid X) : Prop :=
  ∀ (Y : Type u) [MeasurableSpace Y] [StandardBorelSpace Y] (F : Setoid Y), BorelRel F →
    ∀ h : X → Y, Measurable h → (∀ x y, E x y → F (h x) (h y)) →
      ∃ r : X → X, BorelReduction E E r ∧
        ((∃ a : Y, ∀ x, F a (h (r x))) ∨ BorelReduction E F (h ∘ r))

/-- The printed passage between the Borel-target homogeneous-copy
dichotomy and uniform primeness, independent of the ordinal hierarchy. -/
theorem uniformlyPrime_iff_homCopyDichotomy
    {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    (E : Setoid X) (hE : BorelRel E) :
    UniformlyPrime E ↔ HomCopyDichotomy E := by
  constructor
  · intro hu Y _ _ F hF h hh hHom
    let H : Setoid X := ⟨fun x y => F (h x) (h y),
      ⟨fun _ => F.iseqv.refl _,fun hp => F.iseqv.symm hp,fun hp hq => F.iseqv.trans hp hq⟩⟩
    have hH : BorelRel H := hF.preimage ((hh.comp measurable_fst).prodMk (hh.comp measurable_snd))
    rcases hu H hH hHom with ⟨a,r,hr,hfr⟩ | ⟨U,_,hEq,r,hr,hU⟩
    · exact ⟨r,hr,Or.inl ⟨h a,hfr⟩⟩
    · exact ⟨r,hr,Or.inr ⟨hh.comp hr.1,fun x y => (hr.2 x y).trans
        (hEq (r x) (hU (mem_range_self x)) (r y) (hU (mem_range_self y))).symm⟩⟩
  · intro hd H hH hEH
    obtain ⟨r,hr,hresult⟩ := hd X H hH id measurable_id hEH
    rcases hresult with ⟨a,ha⟩ | hred
    · exact Or.inl ⟨a,r,hr,ha⟩
    · let bad : Set (X × X) := {p | H p.1 p.2} \ {p | E p.1 p.2}
      have hb : MeasurableSet bad := hH.diff hE
      have hSafe (x y : X) : (r x,r y) ∉ bad := fun h =>
        h.2 ((hr.2 x y).mp ((hred.2 x y).mpr h.1))
      obtain ⟨U,hU,hrU,hUSafe⟩ := borel_hull_avoids_bad_square hr.1 hb hSafe
      exact Or.inr ⟨U,hU,fun x hx y hy =>
        ⟨fun h => by_contra fun he => hUSafe x hx y hy ⟨h,he⟩,hEH x y⟩,r,hr,hrU⟩

end InvariantsUniversality.RankCut
end

