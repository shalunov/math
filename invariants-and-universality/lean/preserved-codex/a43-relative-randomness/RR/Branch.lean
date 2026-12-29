import RR.Trials
import RR.Words
open MeasureTheory Set RR.Transport
open scoped Classical ENNReal
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.InvariantChoice.FiniteHead
open InvariantsUniversality.Chapter8.ClassHitTests (originalFairPrefix844)
namespace RR.Lottery
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]
structure Code (J : Type) where
  width : ℕ
  read : (Fin width → Bool) ≃ J

def code {b : ℕ} (d : Fintype.card J = 2^b) : Code J :=
  ⟨b,Fintype.equivOfCardEq (by simp [d])⟩
def draw (a : Code J) (x : Tape) := a.read (fun j => x (Nat.pair 0 j))
def next (x : Tape) (i : I) := physicalReadRow x (Words.letter i+1)

theorem rows : MeasurePreserving physicalReadRow fairHaar originalFairRowProduct := by
  have h : Measurable physicalReadRow := Measurable.of_eval physicalReadRow_measurable
  refine ⟨h,?_⟩
  rw [← originalFairRows_flatten_preserves.map_eq,
    Measure.map_map h physicalFlattenRows_measurable]
  have e : physicalReadRow ∘ physicalFlattenRows = id :=
    funext fun x => funext (physicalReadRow_flatten x)
  rw [e, Measure.map_id]

theorem restrict_rows {A : Type} [Fintype A] (e : A → ℕ) (h : Function.Injective e) :
    MeasurePreserving (fun x i => physicalReadRow x (e i)) fairHaar
      (Measure.pi (fun _ : A => fairHaar)) := by
  suffices t : MeasurePreserving (fun x : ℕ → Tape => fun i => x (e i)) originalFairRowProduct
      (Measure.pi (fun _ : A => fairHaar)) from t.comp rows
  refine ⟨Measurable.of_eval fun i => measurable_pi_apply (e i),?_⟩
  let p := Equiv.ofInjective e h
  let q := MeasurableEquiv.piCongrLeft (fun _ : A => Tape) p.symm
  have t : (fun (x : ℕ → Tape) i => x (e i)) = q ∘ (Set.range e).domRestrict := by
    funext x i
    change x (e i) = (Equiv.piCongrLeft (fun _ : A => Tape) p.symm) ((Set.range e).domRestrict x) i
    rw [Equiv.piCongrLeft_apply_eq_cast]
    rfl
  rw [t,← Measure.map_map q.measurable (measurable_pi_iff.2 fun i => measurable_pi_apply i.1)]
  unfold originalFairRowProduct
  rw [Measure.infinitePi_map_restrict',← Measure.infinitePi_eq_pi]
  exact Measure.infinitePi_map_piCongrLeft (fun _ : A => fairHaar) p.symm

variable [MeasurableSpace J] [MeasurableSingletonClass J]
def uniform (J : Type) [Fintype J] [MeasurableSpace J] : Measure J :=
  (Fintype.card J : ℝ≥0∞)⁻¹ • Measure.count

theorem choice (a : Code J) :
    MeasurePreserving (fun x : Tape => a.read (fun i => x i.val)) fairHaar (uniform J) := by
  have h : Measurable (fun x : Tape => a.read (fun i => x i.val)) :=
    (measurable_of_countable a.read).comp (Measurable.of_eval fun i => measurable_pi_apply i.val)
  refine ⟨h,Measure.ext_of_singleton fun j => ?_⟩
  rw [Measure.map_apply h (measurableSet_singleton _)]
  have e : (fun x : Tape => a.read (fun i => x i.val)) ⁻¹' {j} =
      {x : Tape | ∀ i : Fin a.width, x i = a.read.symm j i} := by
    ext x
    simp only [mem_preimage,mem_singleton_iff,mem_ofPred_eq,← a.read.eq_symm_apply,
      funext_iff]
  have d : Fintype.card J = 2^a.width := by
    rw [← Fintype.card_congr a.read]
    simp
  rw [e,originalFairPrefix844,uniform,Measure.smul_apply,d]
  simp

theorem split (a : Code J) :
    MeasurePreserving (fun x => (next x (I:=I),draw a x)) fairHaar
      ((Measure.pi (fun _ : I => fairHaar)).prod (uniform J)) := by
  let e : Option I → ℕ := fun i => Option.elim i 0 (fun j => Words.letter j + 1)
  have h : Function.Injective e := by
    intro i j
    cases i <;> cases j <;> simp [e,Words.letter_eq]
  let g := MeasurableEquiv.piOptionEquivProd (fun _ : Option I => Tape)
  have y : MeasurePreserving g.symm
      ((Measure.pi (fun _ : I => fairHaar)).prod fairHaar)
      (Measure.pi fun _ : Option I => fairHaar) :=
    ⟨g.symm.measurable,Measure.pi_map_piOptionEquivProd (fun _ : Option I => fairHaar)⟩
  exact ((MeasurePreserving.id _).prod (choice a)).comp
    ((MeasurePreserving.symm g.symm y).comp (restrict_rows e h))

theorem draw_meas (a : Code J) : Measurable (draw a) :=
  measurable_snd.comp (split (I:=Unit) a).measurable

theorem next_meas (i : I) : Measurable (fun x => next x i) := physicalReadRow_measurable _
theorem coin_eq (m : ℕ) : uniform (Fin m) = Trials.coin m := by simp [uniform,Trials.coin]
end
end RR.Lottery
