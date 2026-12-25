module
public import IU1183MapAR
@[expose] public section
open Set MeasureTheory Filter Function Topology
open scoped Classical ENNReal symmDiff
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
open EventMeasureAlgebra
set_option maxHeartbeats 900000
variable {X J : Type*} [MeasurableSpace X] {μ : Measure X}

def LabelFn.selectOn (a b : LabelFn X J) {s : Set X} (hs : MeasurableSet s) :
    LabelFn X J where
  val x := if x ∈ s then a.val x else b.val x
  countable := by
    refine (a.countable.union b.countable).mono ?_
    rintro _ ⟨x,rfl⟩
    change (if x ∈ s then a.val x else b.val x) ∈ _
    split
    · exact Or.inl (mem_range_self _)
    · exact Or.inr (mem_range_self _)
  fiber j := by
    have e : {x | (if x ∈ s then a.val x else b.val x) = j} =
        (s ∩ {x | a.val x = j}) ∪ (sᶜ ∩ {x | b.val x = j}) := by
      ext x
      by_cases h : x ∈ s <;> simp [h]
    rw [e]
    exact (hs.inter (a.fiber j)).union (hs.compl.inter (b.fiber j))

/-- Swap the two labels at each point of s. -/
def LabelFn.cutSwap (a b : LabelFn X J) {s : Set X} (hs : MeasurableSet s) (z : LabelFn X J) :
    LabelFn X J :=
  ((b.selectOn (a.selectOn z (z.meas_ne b).compl) (z.meas_ne a).compl).selectOn z hs)

theorem LabelFn.cutSwap_val (a b : LabelFn X J) {s : Set X} (hs : MeasurableSet s)
    (z : LabelFn X J) (x : X) :
    (a.cutSwap b hs z).val x =
      if x ∈ s then Equiv.swap (a.val x) (b.val x) (z.val x) else z.val x := by
  simp [cutSwap,selectOn,Equiv.swap_apply_def]

def LabelFn.proxy (a b z : LabelFn X J) : LabelFn X J := a.selectOn z (a.meas_ne b)

theorem LabelFn.proxy_val (a b z : LabelFn X J) (x : X) :
    (a.proxy b z).val x = if a.val x ≠ b.val x then a.val x else z.val x := by
  simp [proxy,selectOn]

namespace MapSpace

def pickLabel (z : MapSpace μ J) : LabelFn X J := (mkLabel_surj μ J z).choose
theorem pick_eq (z : MapSpace μ J) : mkLabel μ (pickLabel z) = z := (mkLabel_surj μ J z).choose_spec

theorem pick_mkLabel (μ : Measure X) (f : LabelFn X J) :
    (pickLabel (mkLabel μ f)).val =ᵐ[μ] f.val :=
  Quotient.exact (pick_eq (mkLabel μ f))

/-- Pointwise transposition cut down by an event. -/
def cutSwap (a b : MapSpace μ J) (c : EventMeasureAlgebra μ) (z : MapSpace μ J) :
    MapSpace μ J :=
  mkLabel μ ((pickLabel a).cutSwap (pickLabel b) c.rep_measurable (pickLabel z))

/-- Ignore the input label on all potential supports of the transposition. -/
def proxy (a b z : MapSpace μ J) : MapSpace μ J :=
  mkLabel μ ((pickLabel a).proxy (pickLabel b) (pickLabel z))

theorem cutSwap_mk (μ : Measure X) (a b : LabelFn X J) {s : Set X} (hs : MeasurableSet s)
    (z : LabelFn X J) :
    cutSwap (mkLabel μ a) (mkLabel μ b) (ofSet μ hs) (mkLabel μ z) =
    mkLabel μ (a.cutSwap b hs z) := by
  have hc := (ofSet_eq_iff μ _ hs).mp (event_ofRep (ofSet μ hs))
  apply Quotient.sound
  change (LabelFn.cutSwap (pickLabel (mkLabel μ a)) (pickLabel (mkLabel μ b))
    (rep_measurable (ofSet μ hs)) (pickLabel (mkLabel μ z))).val =ᵐ[μ] (a.cutSwap b hs z).val
  filter_upwards [pick_mkLabel μ a,pick_mkLabel μ b,pick_mkLabel μ z,hc] with x ha hb hz hx
  rw [LabelFn.cutSwap_val,LabelFn.cutSwap_val,ha,hb,hz]
  change (x ∈ (ofSet μ hs).rep) = (x ∈ s) at hx
  simp only [hx]

theorem proxy_mk (μ : Measure X) (a b z : LabelFn X J) :
    proxy (mkLabel μ a) (mkLabel μ b) (mkLabel μ z) = mkLabel μ (a.proxy b z) := by
  apply Quotient.sound
  change (LabelFn.proxy (pickLabel (mkLabel μ a)) (pickLabel (mkLabel μ b))
    (pickLabel (mkLabel μ z))).val =ᵐ[μ] (a.proxy b z).val
  filter_upwards [pick_mkLabel μ a,pick_mkLabel μ b,pick_mkLabel μ z] with x ha hb hz
  rw [LabelFn.proxy_val,LabelFn.proxy_val,ha,hb,hz]

private theorem mk_of_eq (a b : LabelFn X J) (h : ∀ x, a.val x = b.val x) :
    mkLabel μ a = mkLabel μ b :=
  Quotient.sound (show a.val =ᵐ[μ] b.val from Eventually.of_forall h)

theorem cutSwap_involutive (a b : MapSpace μ J) (c : EventMeasureAlgebra μ) :
    Involutive (cutSwap a b c) := by
  intro z
  obtain ⟨a,rfl⟩ := mkLabel_surj μ J a
  obtain ⟨b,rfl⟩ := mkLabel_surj μ J b
  obtain ⟨z,rfl⟩ := mkLabel_surj μ J z
  obtain ⟨s,hs,rfl⟩ := event_ofSet_exists c
  rw [cutSwap_mk,cutSwap_mk]
  apply mk_of_eq
  intro x
  by_cases hx : x ∈ s <;> simp [LabelFn.cutSwap_val,hx]

theorem proxy_self (a b : MapSpace μ J) : proxy a b a = a := by
  obtain ⟨a,rfl⟩ := mkLabel_surj μ J a
  obtain ⟨b,rfl⟩ := mkLabel_surj μ J b
  rw [proxy_mk]
  apply mk_of_eq
  intro x
  simp [LabelFn.proxy_val]

theorem proxy_cutSwap (a b : MapSpace μ J) (c : EventMeasureAlgebra μ) (z : MapSpace μ J) :
    proxy a b (cutSwap a b c z) = proxy a b z := by
  obtain ⟨a,rfl⟩ := mkLabel_surj μ J a
  obtain ⟨b,rfl⟩ := mkLabel_surj μ J b
  obtain ⟨z,rfl⟩ := mkLabel_surj μ J z
  obtain ⟨s,hs,rfl⟩ := event_ofSet_exists c
  rw [cutSwap_mk,proxy_mk,proxy_mk]
  apply mk_of_eq
  intro x
  by_cases he : a.val x = b.val x <;> simp [LabelFn.proxy_val,LabelFn.cutSwap_val,he]

variable [IsFiniteMeasure μ]

theorem cutSwap_top (a b : MapSpace μ J) : cutSwap a b ⊤ a = b := by
  obtain ⟨a,rfl⟩ := mkLabel_surj μ J a
  obtain ⟨b,rfl⟩ := mkLabel_surj μ J b
  rw [← ofSet_top μ,cutSwap_mk]
  apply mk_of_eq
  intro x
  simp [LabelFn.cutSwap_val]

theorem cutSwap_bot (a b z : MapSpace μ J) : cutSwap a b ⊥ z = z := by
  obtain ⟨a,rfl⟩ := mkLabel_surj μ J a
  obtain ⟨b,rfl⟩ := mkLabel_surj μ J b
  obtain ⟨z,rfl⟩ := mkLabel_surj μ J z
  rw [← ofSet_bot μ,cutSwap_mk]
  apply mk_of_eq
  intro x
  simp [LabelFn.cutSwap_val]

theorem dist_proxy (a b z : MapSpace μ J) : dist z (proxy a b z) ≤ dist a b := by
  obtain ⟨a,rfl⟩ := mkLabel_surj μ J a
  obtain ⟨b,rfl⟩ := mkLabel_surj μ J b
  obtain ⟨z,rfl⟩ := mkLabel_surj μ J z
  rw [proxy_mk,dist_mkLabel,dist_mkLabel]
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro x hx he
  exact hx (by simp [LabelFn.proxy_val,he])

theorem cutSwap_dist (a b : MapSpace μ J) (c : EventMeasureAlgebra μ) (z : MapSpace μ J) :
    dist (cutSwap a b c z) z ≤ min (eventMass c) (dist a b) := by
  obtain ⟨a,rfl⟩ := mkLabel_surj μ J a
  obtain ⟨b,rfl⟩ := mkLabel_surj μ J b
  obtain ⟨z,rfl⟩ := mkLabel_surj μ J z
  obtain ⟨s,hs,rfl⟩ := event_ofSet_exists c
  rw [cutSwap_mk,dist_mkLabel,dist_mkLabel,eventMass_ofSet]
  refine le_min (measureReal_mono ?_ (measure_ne_top _ _)) (measureReal_mono ?_ (measure_ne_top _ _))
  · intro x hx
    by_contra h
    exact hx (by simp [LabelFn.cutSwap_val,h])
  · intro x hx he
    exact hx (by simp [LabelFn.cutSwap_val,he])

theorem cutSwap_lipschitz (a a' b b' : MapSpace μ J) (c c' : EventMeasureAlgebra μ)
    (z z' : MapSpace μ J) :
    dist (cutSwap a b c z) (cutSwap a' b' c' z') ≤
      dist a a' + dist b b' + dist c c' + dist z z' := by
  obtain ⟨a,rfl⟩ := mkLabel_surj μ J a
  obtain ⟨a',rfl⟩ := mkLabel_surj μ J a'
  obtain ⟨b,rfl⟩ := mkLabel_surj μ J b
  obtain ⟨b',rfl⟩ := mkLabel_surj μ J b'
  obtain ⟨z,rfl⟩ := mkLabel_surj μ J z
  obtain ⟨z',rfl⟩ := mkLabel_surj μ J z'
  obtain ⟨s,hs,rfl⟩ := event_ofSet_exists c
  obtain ⟨s',hs',rfl⟩ := event_ofSet_exists c'
  rw [cutSwap_mk,cutSwap_mk,dist_mkLabel,dist_mkLabel,dist_mkLabel,event_dist_ofSet,dist_mkLabel]
  let A := {x | a.val x ≠ a'.val x}
  let B := {x | b.val x ≠ b'.val x}
  let Z := {x | z.val x ≠ z'.val x}
  refine (measureReal_mono (s₂ := A ∪ B ∪ (s ∆ s') ∪ Z) ?_ (measure_ne_top _ _)).trans ?_
  · intro x hx
    by_cases ha : a.val x = a'.val x
    · by_cases hb : b.val x = b'.val x
      · by_cases hz : z.val x = z'.val x
        · refine Or.inl (Or.inr ?_)
          rw [mem_symmDiff]
          by_cases h : x ∈ s <;> by_cases h' : x ∈ s'
          · exact False.elim (hx (by simp [LabelFn.cutSwap_val,ha,hb,h,h',hz]))
          · exact Or.inl ⟨h,h'⟩
          · exact Or.inr ⟨h',h⟩
          · exact False.elim (hx (by simp [LabelFn.cutSwap_val,h,h',hz]))
        · exact Or.inr hz
      · exact Or.inl (Or.inl (Or.inr hb))
    · exact Or.inl (Or.inl (Or.inl ha))
  · exact (measureReal_union_le _ _).trans (add_le_add_left
      ((measureReal_union_le _ _).trans (add_le_add_left (measureReal_union_le _ _) _)) _)

