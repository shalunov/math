import IU1077Bridge

set_option autoImplicit false
open scoped Classical
namespace IU1077
noncomputable section
open Function MeasureTheory Measure Set Filter

variable {G : Type}

def xor (x y : Shots G) : Shots G := fun g => x g ^^ y g

theorem xor_measurable : Measurable (fun p : Pair G => xor p.1 p.2) :=
  measurable_pi_iff.mpr fun g => by
    have h : Measurable (fun p : Pair G => (p.1 g,p.2 g)) :=
      ((measurable_pi_apply g).comp measurable_fst).prodMk ((measurable_pi_apply g).comp measurable_snd)
    exact (measurable_of_countable (fun a : Bool × Bool => a.1 ^^ a.2)).comp h

theorem xor_coin (a : Bool) : coin.map (a ^^ ·) = coin := by
  apply Measure.ext_of_singleton
  intro b
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  have he : (a ^^ ·) ⁻¹' ({b} : Set Bool) = {a ^^ b} := by
    ext d
    change (a ^^ d) = b ↔ d = (a ^^ b)
    cases a <;> cases b <;> cases d <;> decide
  rw [he,equal_coin,equal_coin]

theorem xor_preserving (a : Shots G) : MeasurePreserving (xor a) (fair G) (fair G) := by
  refine ⟨xor_measurable.comp (measurable_const.prodMk measurable_id),?_⟩
  have h := infinitePi_map_pi (fun _ : G => coin)
    (f := fun i => (a i ^^ ·)) (fun _ => measurable_of_countable _)
  simp_rw [xor_coin] at h
  exact h

theorem shear {f : Shots G → Shots G} (mf : Measurable f) :
    MeasurePreserving (fun p : Pair G => (p.1,xor (f p.1) p.2)) (pairs G) (pairs G) := by
  have m : Measurable (fun p : Pair G => (p.1,xor (f p.1) p.2)) := measurable_fst.prodMk
    (xor_measurable.comp ((mf.comp measurable_fst).prodMk (measurable_snd (β := Shots G))))
  refine ⟨m,?_⟩
  ext A ma
  rw [Measure.map_apply m ma,Measure.prod_apply (m ma),Measure.prod_apply ma]
  apply lintegral_congr
  intro x
  exact (xor_preserving (f x)).measure_preimage (measurable_prodMk_left ma).nullMeasurableSet

def delta (p : Pair G) := xor p.1 p.2

theorem delta_preserves (G : Type) : MeasurePreserving delta (pairs G) (fair G) :=
  measurePreserving_snd.comp (shear measurable_id)

variable [Group G]

/-- A coordinate change controlled by the stationary difference sample.
At the empty mask this is the first projection. The full mask gives the second. -/
def mask (A : Set (Shots G)) (z : Shots G) (g : G) :=
  if shift g⁻¹ z ∈ A then z g else false

def mix (A : Set (Shots G)) (p : Pair G) := xor (mask A (delta p)) p.1

theorem mix_preserves {A : Set (Shots G)} (ma : MeasurableSet A) :
    MeasurePreserving (mix A) (pairs G) (fair G) := by
  have m : Measurable (mask A) := measurable_pi_iff.mpr fun g =>
    Measurable.ite (shift_measurable g⁻¹ ma) (measurable_pi_apply g) measurable_const
  have sw : MeasurePreserving Prod.swap (pairs G) (pairs G) := measurePreserving_swap
  exact measurePreserving_snd.comp ((shear m).comp (sw.comp (shear measurable_id)))

theorem mix_empty : mix (∅ : Set (Shots G)) = Prod.fst := by
  funext p g
  simp [mix,xor,mask]

theorem mix_all : mix (univ : Set (Shots G)) = Prod.snd := by
  funext p g
  simp only [mix,xor,mask,delta,mem_univ,ite_true]
  cases p.1 g <;> cases p.2 g <;> rfl

theorem mix_shift (A : Set (Shots G)) (p : Pair G) (g : G) :
    mix A (simultaneous g p) = shift g (mix A p) := by
  have hd : delta (simultaneous g p) = shift g (delta p) := rfl
  funext a
  change ((if shift a⁻¹ (delta (simultaneous g p)) ∈ A then
    delta (simultaneous g p) a else false) ^^ p.1 (g⁻¹ * a)) = _
  rw [hd,← shift_mul]
  simp only [mix,xor,mask,shift,mul_inv_rev,inv_inv]

theorem mix_step (A B : Set (Shots G)) (mb : MeasurableSet B) (g : G) :
    (pairs G).real {p | mix (B ∪ A) p g ≠ mix A p g} ≤ (fair G).real B := by
  have mp := (shift_preserving g⁻¹).comp (delta_preserves G)
  rw [← mp.measureReal_preimage mb.nullMeasurableSet]
  refine measureReal_mono ?_
  intro p hp
  by_contra h
  change shift g⁻¹ (delta p) ∉ B at h
  apply hp
  simp only [mix,xor,mask,mem_union,h,false_or]

end
end IU1077
