import Lipecki2013.Decomposition
import Lipecki2015.Affine
noncomputable section
open Set Filter MeasureTheory Function Topology InvariantsAndUniversality.MeasureGeometry
open scoped ENNReal NNReal
namespace Lipecki2013
set_option maxHeartbeats 340000
variable {Ω : Type*}


open Lipecki2015

section
variable {r : MeasurableSpace Ω}

def plus (a b : Charge r) : Charge r where
  value E := a.value E + b.value E
  empty := by rw [a.empty,b.empty,add_zero]
  finite_univ := ENNReal.add_ne_top.mpr ⟨a.finite_univ,b.finite_univ⟩
  add_disjoint C D h := by rw [a.add_disjoint C D h,b.add_disjoint C D h,add_add_add_comm]

def slice (x : Charge r) (B : Event r) : Charge r where
  value A := x.value ⟨A.1 ∩ B.1,(@MeasurableSet.inter Ω r _ _ A.2 B.2)⟩
  empty := by
    have e : (⟨∅ ∩ B.1,(@MeasurableSet.inter Ω r _ _ MeasurableSet.empty B.2)⟩ : Event r) =
        ⟨∅,MeasurableSet.empty⟩ := Subtype.ext (empty_inter _)
    rw [e]
    exact x.empty
  finite_univ := x.finite _
  add_disjoint C D h := by
    let a : Event r := ⟨C.1 ∩ B.1,(@MeasurableSet.inter Ω r _ _ C.2 B.2)⟩
    let b : Event r := ⟨D.1 ∩ B.1,(@MeasurableSet.inter Ω r _ _ D.2 B.2)⟩
    have d : Disjoint a.1 b.1 := h.mono inter_subset_left inter_subset_left
    rw [← x.add_disjoint a b d]
    exact congrArg x.value (Subtype.ext (union_inter_distrib_right _ _ _))

def flip (B : Event r) : Event r := ⟨B.1ᶜ,@MeasurableSet.compl Ω _ r B.2⟩

theorem value_split (x : Charge r) (B A : Event r) :
    x.value A = (slice x B).value A + (slice x (flip B)).value A := by
  let a : Event r := ⟨A.1 ∩ B.1,(@MeasurableSet.inter Ω r _ _ A.2 B.2)⟩
  let b : Event r := ⟨A.1 ∩ B.1ᶜ,(@MeasurableSet.inter Ω r _ _ A.2 (flip B).2)⟩
  have h : Disjoint a.1 b.1 := Set.disjoint_left.mpr fun _ p q => q.2 p.2
  change _ = x.value a + x.value b
  rw [← x.add_disjoint a b h]
  exact congrArg x.value (Subtype.ext (inter_union_sdiff A.1 B.1).symm)

theorem mass_slice (x : Charge r) (B : Event r) : mass (slice x B) = x.value B :=
  congrArg x.value (Subtype.ext (univ_inter _))

theorem vanish (x : Charge r) {B : Event r} (h : x.value B = 0) (E : Event r) :
    (slice x B).value E = 0 :=
  nonpos_iff_eq_zero.mp ((x.mono (u := ⟨E.1 ∩ B.1,@MeasurableSet.inter Ω r _ _ E.2 B.2⟩)
    (v := B) inter_subset_right).trans_eq h)

theorem pure_mass_le (x : Charge r) (B : Event r)
    (h : @RawChargeCountablyAdditive Ω r (slice x (flip B))) :
    mass (purePart x) ≤ x.value B := by
  let : MeasurableSpace Ω := r
  obtain ⟨v,hv⟩ := h
  obtain ⟨w,k,max⟩ := max_ca x
  have b : Minor x v := by
    intro E
    rw [hv E,value_split x B E]
    exact le_add_left le_rfl
  have l := max v b univ
  have e : v univ = x.value (flip B) :=
    (hv ⟨univ,MeasurableSet.univ⟩).trans (mass_slice x _)
  rw [component_eq k max (purePart_spec x)]
  change mass x - w univ ≤ x.value B
  apply tsub_le_iff_right.mpr
  have t := value_split x B ⟨univ,MeasurableSet.univ⟩
  change mass x = mass (slice x B) + mass (slice x (flip B)) at t
  rw [mass_slice,mass_slice,← e] at t
  exact t.le.trans (add_le_add le_rfl l)
end

theorem zero_iff [r : MeasurableSpace Ω] (d : Charge r) :
    mass (purePart d) = 0 ↔ RawChargeCountablyAdditive d := by
  constructor
  · intro h
    obtain ⟨v,e⟩ := (purePart_spec d).2
    refine ⟨v,fun E => ?_⟩
    have t := (purePart d).mono (u := E) (v := ⟨univ,MeasurableSet.univ⟩) (subset_univ _)
    rw [e E,nonpos_iff_eq_zero.mp (t.trans_eq h),zero_add]
  · intro h
    obtain ⟨v,hv⟩ := h
    obtain ⟨w,k,max⟩ := max_ca d
    have g := max v (fun E => (hv E).le) univ
    rw [component_eq k max (purePart_spec d)]
    exact tsub_eq_zero_iff_le.mpr ((hv ⟨univ,MeasurableSet.univ⟩).symm.le.trans g)


abbrev Extensions {m : MeasurableSpace Ω} (μ : @Measure Ω m) [@IsFiniteMeasure Ω m μ]
    (n : MeasurableSpace Ω) :=
  Family (rawBaseMeasureCharge μ) (rawPureStoneInclusion m n)

variable {m n : MeasurableSpace Ω}
variable {μ : @Measure Ω m} [@IsFiniteMeasure Ω m μ] {U : Set Ω}

def Extreme (x : Extensions μ n) : Prop :=
  ∀ y z : Extensions μ n, ∀ a b : ℝ≥0, a ≠ 0 → b ≠ 0 → a+b=1 →
    Family.Mix a b y z x → y = x ∧ z = x

def IsCA (x : Extensions μ n) : Prop := @RawChargeCountablyAdditive Ω (m ⊔ n) x.raw

def liftEvent (n : MeasurableSpace Ω) (h : RawMS m U) : Event (m ⊔ n) :=
  ⟨U,(le_sup_left : m ≤ m ⊔ n) _ h⟩

theorem value_base (x : Extensions μ n) (h : RawMS m U) :
    x.raw.value (liftEvent n h) = μ U := x.property ⟨U,h⟩

theorem mass_ext (x : Extensions μ n) : mass x.raw = μ univ :=
  value_base x MeasurableSet.univ

abbrev part {r : MeasurableSpace Ω} (d : Charge r) := @purePart Ω r d

theorem zero_iff_ca (x : Extensions μ n) : mass (part x.raw) = 0 ↔ IsCA x :=
  @zero_iff Ω (m ⊔ n) x.raw
end Lipecki2013
