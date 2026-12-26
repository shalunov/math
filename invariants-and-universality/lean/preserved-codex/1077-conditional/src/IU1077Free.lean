import IU1077Powers
import LNEnumerate

set_option autoImplicit false
open scoped Classical
namespace IU1077
noncomputable section
open Function Set MeasureTheory ProbabilityTheory Filter
variable {D : Type} [Group D]

abbrev Tape (D : Type) := Probe D → Bool

theorem free_probe [Infinite D] [Countable D] (e : F₂ →* Probe D)
    (he : Injective e) (h1 : ∀ w, (e w).1 = 1) :
    ∀ᵐ x ∂fair (Probe D), ∀ w, shift (e w) x = x → w = 1 := by
  apply ae_all_iff.mpr
  intro w
  by_cases hw : w = 1
  · exact ae_of_all _ fun _ _ => hw
  let g := e w
  have hg : g ≠ 1 := fun h => hw (he (h.trans (map_one e).symm))
  let A := {x : Tape D | shift g x = x}
  have ma : MeasurableSet A := measurableSet_eq_fun (shift_measurable g) measurable_id
  let H := (MonoidHom.inl D F₂).range
  have : Infinite H := Infinite.of_injective
    (fun d : D => (⟨(d,1),d,rfl⟩ : H))
    (fun _ _ h => congrArg (fun k : H => k.val.1) h)
  have hi (h : Probe D) (hh : h ∈ H) : ∀ᵐ x ∂fair (Probe D), x ∈ A ↔ shift h x ∈ A := by
    obtain ⟨d,rfl⟩ := hh
    have hc : g * (d,1) = (d,1) * g := by
      apply Prod.ext <;> simp [g,h1]
    apply ae_of_all
    intro x
    change shift g x = x ↔ shift g (shift (d,1) x) = shift (d,1) x
    rw [← shift_mul,hc,shift_mul]
    exact (show Injective (shift (d,(1 : F₂))) from
      LeftInverse.injective (g := shift ((d,(1 : F₂))⁻¹)) (fun _ => by
        rw [← shift_mul,inv_mul_cancel,shift_one])).eq_iff.symm
  have nz : coin {true} ≠ 0 := by
    intro ht
    have hf : coin {false} = 0 :=
      ((equal_coin false).trans (equal_coin true).symm).trans ht
    have heq : ({true} : Set Bool) ∪ {false} = univ := by
      ext b
      cases b <;> simp
    have h := measure_union_le (μ := coin) {true} {false}
    rw [heq,measure_univ,ht,hf,zero_add] at h
    exact one_ne_zero (le_antisymm h bot_le)
  rcases ergodic_shift H A ma hi with ha|ha
  · apply ae_iff.mpr
    exact measure_mono_null (fun x hx => by
      change shift (e w) x = x
      exact of_not_not (fun h => hx (fun hx' => (h hx').elim))) ha
  have hi' : iIndepFun (fun (i : Probe D) (x : Tape D) => x i) (fair (Probe D)) :=
    iIndepFun_infinitePi (P := fun _ : Probe D => coin) (X := fun _ x => x)
      (fun _ => measurable_id)
  have h := (hi'.indepFun hg).measure_inter_preimage_eq_mul {true} {false}
    (measurableSet_singleton _) (measurableSet_singleton _)
  have hp (i : Probe D) (b : Bool) :
      fair (Probe D) ((fun x : Tape D => x i) ⁻¹' {b}) = coin {b} :=
    (measurePreserving_eval_infinitePi (fun _ : Probe D => coin) i).measure_preimage
      (measurableSet_singleton b).nullMeasurableSet
  rw [hp,hp,equal_coin false,← equal_coin true] at h
  exfalso
  apply mul_ne_zero nz nz
  rw [← h]
  apply measure_mono_null _ ha
  intro x hx heq
  have ht : x g = true := hx.1
  have hf : x 1 = false := hx.2
  have hh := congrFun (show shift g x = x from heq) g
  simp [shift,ht,hf] at hh

end
end IU1077
