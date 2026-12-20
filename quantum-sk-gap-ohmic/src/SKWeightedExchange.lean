module
public import SKThermalCost

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {ι : Type} [Fintype ι] {S : Finset ι} {e : ι} {f : (ι → ℝ) → ℝ} {L : ι → ℝ}

abbrev wcTwins (ι : Type) := (ι → ℝ) × (ι → ℝ)
abbrev wctwins (ι : Type) [Fintype ι] := (white ι).prod (white ι)

def wcswitchAt (S : Finset (ι)) (x : wcTwins ι) : (ι → ℝ) :=
  fun i => if i ∈ S then x.2 i else x.1 i

def wcexchange (S : Finset (ι)) (x : wcTwins ι) : wcTwins ι :=
  (wcswitchAt S x, wcswitchAt S x.swap)

theorem wcexchange_preserves (S : Finset (ι)) :
    MeasurePreserving (wcexchange S) (wctwins ι) (wctwins ι) := by
  let m : Measure ℝ := gaussianReal 0 1
  let T := fun i : ι => if i ∈ S then (Prod.swap : ℝ × ℝ → ℝ × ℝ) else id
  have h (i) : MeasurePreserving (T i) (m.prod m) (m.prod m) := by
    unfold T;split
    · exact ⟨measurable_swap,Measure.prod_swap⟩
    exact MeasurePreserving.id _
  have a := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (ι) (fun _ => m) (fun _ => m)
  have b := a.comp ((measurePreserving_pi _ _ h).comp (MeasurePreserving.symm _ a))
  convert b using 1 <;> try rfl
  funext x
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · change (if i ∈ S then x.2 i else x.1 i) = (T i (x.1 i,x.2 i)).1
    unfold T;split <;> rfl
  · change (if i ∈ S then x.1 i else x.2 i) = (T i (x.1 i,x.2 i)).2
    unfold T;split <;> rfl

theorem wcSwitchPreserves (S : Finset (ι)) :
    MeasurePreserving (wcswitchAt S) (wctwins ι) (white ι) :=
  measurePreserving_fst.comp (wcexchange_preserves S)

omit [Fintype ι] in
theorem wcSwitchFresh (he : e ∉ S) (x : wcTwins ι) :
    wcswitchAt S (wcexchange {e} x) = wcswitchAt (insert e S) x := by
  funext i
  by_cases h : i = e
  · subst i;simp [wcexchange,wcswitchAt,he]
  simp [wcexchange,wcswitchAt,h]

omit [Fintype ι] in
theorem wcSwitchBack (he : e ∉ S) (x : wcTwins ι) :
    wcswitchAt (insert e S) (wcexchange {e} x) = wcswitchAt S x := by
  funext i
  by_cases h : i = e
  · subst i;simp [wcexchange,wcswitchAt,he]
  simp [wcexchange,wcswitchAt,h]

def wchybrid (f : (ι → ℝ) → ℝ) (S : Finset (ι)) (x : wcTwins ι) :=
  f x.1 * f (wcswitchAt S x)

theorem wchybrid_int (h : MemLp f 2 (white ι)) (S : Finset (ι)) :
    Integrable (wchybrid f S) (wctwins ι) :=
  (h.comp_measurePreserving measurePreserving_fst).integrable_mul
    (h.comp_measurePreserving (wcSwitchPreserves S))

theorem wcexchange_integral {g : wcTwins ι → ℝ} (i : Integrable g (wctwins ι)) (S : Finset (ι)) :
    (∫ x, g (wcexchange S x) ∂wctwins ι) = ∫ x, g x ∂wctwins ι := by
  have a := wcexchange_preserves S
  have b := i.aestronglyMeasurable
  rw [← a.map_eq] at b
  exact (integral_map a.measurable.aemeasurable b).symm.trans (by rw [a.map_eq])

theorem wchybrid_difference (h : MemLp f 2 (white ι)) (he : e ∉ S) :
    2*((∫ x, wchybrid f S x ∂wctwins ι) - ∫ x, wchybrid f (insert e S) x ∂wctwins ι) =
      ∫ x, (f x.1 - f (wcswitchAt {e} x)) * (f (wcswitchAt S x) - f (wcswitchAt (insert e S) x))
        ∂wctwins ι := by
  let g := wchybrid f S - wchybrid f (insert e S)
  have i : Integrable g (wctwins ι) := (wchybrid_int h _).sub (wchybrid_int h _)
  rw [← integral_sub (wchybrid_int h _) (wchybrid_int h _),two_mul]
  change (∫ x, g x ∂wctwins ι) + (∫ x, g x ∂wctwins ι) = _
  conv_lhs => rhs;rw [← wcexchange_integral i {e}]
  erw [← integral_add i ((wcexchange_preserves {e}).integrable_comp_of_integrable i)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Function.comp_apply,g,Pi.sub_apply,wchybrid,wcSwitchBack he,wcSwitchFresh he]
  change f x.1 * _ - f x.1 * _ + (f (wcswitchAt {e} x) * _ - f (wcswitchAt {e} x) * _) = _
  ring



-- REPORTS
end SK
end
end
#check SK.wcexchange_preserves
#print axioms SK.wcexchange_preserves
#check SK.wcSwitchPreserves
#print axioms SK.wcSwitchPreserves
#check SK.wcSwitchFresh
#print axioms SK.wcSwitchFresh
#check SK.wcSwitchBack
#print axioms SK.wcSwitchBack
#check SK.wchybrid_int
#print axioms SK.wchybrid_int
#check SK.wcexchange_integral
#print axioms SK.wcexchange_integral
#check SK.wchybrid_difference
#print axioms SK.wchybrid_difference
