import IUPrinted15127ActualElevenMaskOneIntervalPacketTestsAndEmbeddingTransport
import Mathlib.SetTheory.Cardinal.Arithmetic

/-! The original one coordinate per maximal convex zero run. Each run
is the set of points connected to one zero by a zero closed interval;
taking the range of this set-valued map eliminates repeated centers. -/

open scoped Cardinal

namespace InvariantsUniversality.OneHornD8

universe u

variable {X : Type u} [LinearOrder X] (f : X→X→Bool)

def zeroSpan (k i j : X) : Prop :=
  ∀ b ∈ Set.Icc (min i j) (max i j), f b k=false

theorem zeroSpan_symm {k i j : X} (h : zeroSpan f k i j) : zeroSpan f k j i := by
  simpa only [zeroSpan,min_comm,max_comm] using h

/-- The actual span between the exterior two points lies in the union
of the two spans cut at the middle named point, in any linear order. -/
private theorem iccSpan_union {i j k b : X}
    (hb : b ∈ Set.Icc (min i k) (max i k)) :
    b ∈ Set.Icc (min i j) (max i j) ∨ b ∈ Set.Icc (min j k) (max j k) := by
  rcases le_total b j with hj | hj
  · rcases min_le_iff.mp hb.1 with hi | hk
    · exact .inl ⟨(min_le_left _ _).trans hi,hj.trans (le_max_right _ _)⟩
    · exact .inr ⟨(min_le_right _ _).trans hk,hj.trans (le_max_left _ _)⟩
  · rcases le_max_iff.mp hb.2 with hi | hk
    · exact .inl ⟨(min_le_right _ _).trans hj,hi.trans (le_max_left _ _)⟩
    · exact .inr ⟨(min_le_left _ _).trans hj,hk.trans (le_max_right _ _)⟩

theorem zeroSpan_trans {k i j x : X} (h₁ : zeroSpan f k i j) (h₂ : zeroSpan f k j x) :
    zeroSpan f k i x := by
  intro b hb
  exact (iccSpan_union (j:=j) hb).elim (h₁ b) (h₂ b)

abbrev ZeroSeed (k : X) := {i : X // i<k ∧ f i k=false}

def zeroRunAround (k : X) (i : ZeroSeed f k) : Set X :=
  {j | j<k ∧ zeroSpan f k i.val j}

theorem zeroRunAround_center (k : X) (i : ZeroSeed f k) :
    i.val ∈ zeroRunAround f k i := by
  refine ⟨i.property.1,?_⟩
  intro b hb
  have he : b=i.val := by simpa using hb
  exact he.symm ▸ i.property.2

theorem zeroRunAround_zero {k : X} {i : ZeroSeed f k} {j : X}
    (h : j ∈ zeroRunAround f k i) : f j k=false :=
  h.2 j ⟨min_le_right _ _,le_max_right _ _⟩

theorem zeroRunAround_between {k : X} {i : ZeroSeed f k} {p q b : X}
    (hp : p ∈ zeroRunAround f k i) (hq : q ∈ zeroRunAround f k i) (hpb : p≤b) (hbq : b≤q) :
    b ∈ zeroRunAround f k i := by
  refine ⟨lt_of_le_of_lt hbq hq.1,?_⟩
  intro t ht
  rcases le_total i.val b with hib | hbi
  · rw [min_eq_left hib,max_eq_right hib] at ht
    exact hq.2 t ⟨(min_le_left _ _).trans ht.1,(ht.2.trans hbq).trans (le_max_right _ _)⟩
  · rw [min_eq_right hbi,max_eq_left hbi] at ht
    exact hp.2 t ⟨(min_le_right _ _).trans (hpb.trans ht.1),ht.2.trans (le_max_left _ _)⟩

/-- This is maximal among convex sets of zero places below k
which contain the named zero. Thus the range construction is literally
one carrier per nonempty maximal zero run. -/
theorem zeroRunAround_maximal {k : X} (o : ZeroSeed f k) (R : Set X)
    (ho : o.val∈R) (hR : ∀ x∈R,x<k ∧ f x k=false)
    (hConv : ∀ a∈R,∀ b∈R,∀ t,a≤t → t≤b → t∈R) :
    R ⊆ zeroRunAround f k o := by
  intro j hj
  refine ⟨(hR j hj).1,?_⟩
  intro t ht
  rcases le_total o.val j with h | h
  · rw [min_eq_left h,max_eq_right h] at ht
    exact (hR t (hConv o.val ho j hj t ht.1 ht.2)).2
  · rw [min_eq_right h,max_eq_left h] at ht
    exact (hR t (hConv j hj o.val ho t ht.1 ht.2)).2

theorem zeroRunAround_membership_agrees {k i j : X} (hi : i<k) (hj : j<k)
    (hij : zeroSpan f k i j) (o : ZeroSeed f k) :
    i∈zeroRunAround f k o ↔ j∈zeroRunAround f k o :=
  ⟨fun h=>⟨hj,zeroSpan_trans f h.2 hij⟩,fun h=>⟨hi,zeroSpan_trans f h.2 (zeroSpan_symm f hij)⟩⟩

abbrev ZeroRunsAt (k : X) := Set.range (zeroRunAround f k)
abbrev ActualZeroRunCoordinates := Σ k : X, ZeroRunsAt f k

def coordinateHasRole (q : ActualZeroRunCoordinates f) (i : X) : Prop := i∈q.2.val

theorem coordinate_zero {q : ActualZeroRunCoordinates f} {i : X}
    (hi : coordinateHasRole f q i) : f i q.1=false := by
  obtain ⟨o,ho⟩ := q.2.property
  unfold coordinateHasRole at hi
  exact zeroRunAround_zero f (ho.symm ▸ hi)

theorem coordinate_convex {q : ActualZeroRunCoordinates f} {i j b : X}
    (hi : coordinateHasRole f q i) (hj : coordinateHasRole f q j) (hib : i≤b) (hbj : b≤j) :
    coordinateHasRole f q b := by
  obtain ⟨o,ho⟩ := q.2.property
  have hi' : i∈zeroRunAround f q.1 o := ho.symm ▸ hi
  have hj' : j∈zeroRunAround f q.1 o := ho.symm ▸ hj
  unfold coordinateHasRole
  exact ho ▸ zeroRunAround_between f hi' hj' hib hbj

theorem coordinate_agrees_on_zero_span {q : ActualZeroRunCoordinates f} {i j : X}
    (hi : i<q.1) (hj : j<q.1) (hij : zeroSpan f q.1 i j) :
    coordinateHasRole f q i ↔ coordinateHasRole f q j := by
  obtain ⟨o,ho⟩ := q.2.property
  unfold coordinateHasRole
  exact ho ▸ zeroRunAround_membership_agrees f hi hj hij o

def needsTaskA (q : ActualZeroRunCoordinates f) (β : X) : Prop :=
  ∃ i,coordinateHasRole f q i ∧ i<β ∧ f i β=false

def needsTaskC (q : ActualZeroRunCoordinates f) (β : X) : Prop :=
  ∃ j,coordinateHasRole f q j ∧ β<j ∧ f β j=true

def needsTaskW (q : ActualZeroRunCoordinates f) (β : X) : Prop :=
  β<q.1 ∧ f β q.1=true

theorem original_three_tasks_never_coincide (q : ActualZeroRunCoordinates f) (β : X)
    (hA : needsTaskA f q β) (hC : needsTaskC f q β) (hW : needsTaskW f q β) : False := by
  obtain ⟨i,hi,hiβ,_⟩ := hA
  obtain ⟨j,hj,hβj,_⟩ := hC
  have h0 := coordinate_zero f (coordinate_convex f hi hj hiβ.le hβj.le)
  exact Bool.noConfusion (h0.symm.trans hW.2)

theorem actualZeroRunCoordinates_card_le (κ : Cardinal.{u}) (hκ : Cardinal.aleph0≤κ) (hX : #X≤κ) :
    #(ActualZeroRunCoordinates f)≤κ := by
  calc
    #(ActualZeroRunCoordinates f) = Cardinal.sum (fun k=>#(ZeroRunsAt f k : Type u)) :=
      Cardinal.mk_sigma _
    _ ≤ Cardinal.sum (fun _ : X=>κ) :=
      Cardinal.sum_le_sum _ _ (fun k =>
        (Cardinal.mk_range_le (f:=zeroRunAround f k)).trans ((Cardinal.mk_set_le _).trans hX))
    _ = #X * κ := Cardinal.sum_const' _ _
    _ ≤ κ := Cardinal.mul_le_of_le hκ hX le_rfl

end InvariantsUniversality.OneHornD8
