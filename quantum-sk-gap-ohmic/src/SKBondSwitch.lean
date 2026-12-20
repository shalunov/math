module
public import SKProbePassage

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {β Γ : ℝ}
open ProbabilityTheory
variable {S : Finset (Bond n)} {e : Bond n} {f : Sample n → ℝ} {L : ℝ}

abbrev Twins (n : ℕ) := Sample n × Sample n
abbrev twins (n : ℕ) := (disorder n).prod (disorder n)

def switchAt (S : Finset (Bond n)) (x : Twins n) : Sample n :=
  fun i => if i ∈ S then x.2 i else x.1 i

def exchange (S : Finset (Bond n)) (x : Twins n) : Twins n :=
  (switchAt S x, switchAt S x.swap)

theorem exchange_preserves (S : Finset (Bond n)) :
    MeasurePreserving (exchange S) (twins n) (twins n) := by
  let m : Measure ℝ := gaussianReal 0 1
  let T := fun i : Bond n => if i ∈ S then (Prod.swap : ℝ × ℝ → ℝ × ℝ) else id
  have h (i) : MeasurePreserving (T i) (m.prod m) (m.prod m) := by
    unfold T;split
    · exact ⟨measurable_swap,Measure.prod_swap⟩
    exact MeasurePreserving.id _
  have a := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Bond n) (fun _ => m) (fun _ => m)
  have b := a.comp ((measurePreserving_pi _ _ h).comp (MeasurePreserving.symm _ a))
  convert b using 1 <;> try rfl
  funext x
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · change (if i ∈ S then x.2 i else x.1 i) = (T i (x.1 i,x.2 i)).1
    unfold T;split <;> rfl
  · change (if i ∈ S then x.1 i else x.2 i) = (T i (x.1 i,x.2 i)).2
    unfold T;split <;> rfl

theorem switch_preserves (S : Finset (Bond n)) :
    MeasurePreserving (switchAt S) (twins n) (disorder n) :=
  measurePreserving_fst.comp (exchange_preserves S)

theorem switch_fresh (he : e ∉ S) (x : Twins n) :
    switchAt S (exchange {e} x) = switchAt (insert e S) x := by
  funext i
  by_cases h : i = e
  · subst i;simp [exchange,switchAt,he]
  simp [exchange,switchAt,h]

theorem switch_back (he : e ∉ S) (x : Twins n) :
    switchAt (insert e S) (exchange {e} x) = switchAt S x := by
  funext i
  by_cases h : i = e
  · subst i;simp [exchange,switchAt,he]
  simp [exchange,switchAt,h]

def hybrid (f : Sample n → ℝ) (S : Finset (Bond n)) (x : Twins n) :=
  f x.1 * f (switchAt S x)

theorem hybrid_int (h : MemLp f 2 (disorder n)) (S : Finset (Bond n)) :
    Integrable (hybrid f S) (twins n) :=
  (h.comp_measurePreserving measurePreserving_fst).integrable_mul
    (h.comp_measurePreserving (switch_preserves S))

theorem exchange_integral {g : Twins n → ℝ} (i : Integrable g (twins n)) (S : Finset (Bond n)) :
    (∫ x, g (exchange S x) ∂twins n) = ∫ x, g x ∂twins n := by
  have a := exchange_preserves S
  have b := i.aestronglyMeasurable
  rw [← a.map_eq] at b
  exact (integral_map a.measurable.aemeasurable b).symm.trans (by rw [a.map_eq])

theorem hybrid_difference (h : MemLp f 2 (disorder n)) (he : e ∉ S) :
    2*((∫ x, hybrid f S x ∂twins n) - ∫ x, hybrid f (insert e S) x ∂twins n) =
      ∫ x, (f x.1 - f (switchAt {e} x)) * (f (switchAt S x) - f (switchAt (insert e S) x))
        ∂twins n := by
  let g := hybrid f S - hybrid f (insert e S)
  have i : Integrable g (twins n) := (hybrid_int h _).sub (hybrid_int h _)
  rw [← integral_sub (hybrid_int h _) (hybrid_int h _),two_mul]
  change (∫ x, g x ∂twins n) + (∫ x, g x ∂twins n) = _
  conv_lhs => rhs;rw [← exchange_integral i {e}]
  erw [← integral_add i ((exchange_preserves {e}).integrable_comp_of_integrable i)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Function.comp_apply,g,Pi.sub_apply,hybrid,switch_back he,switch_fresh he]
  change f x.1 * _ - f x.1 * _ + (f (switchAt {e} x) * _ - f (switchAt {e} x) * _) = _
  ring

-- REPORTS
end SK
end
end
#check SK.exchange_preserves
#print axioms SK.exchange_preserves
#check SK.switch_preserves
#print axioms SK.switch_preserves
#check SK.switch_fresh
#print axioms SK.switch_fresh
#check SK.switch_back
#print axioms SK.switch_back
#check SK.hybrid_int
#print axioms SK.hybrid_int
#check SK.exchange_integral
#print axioms SK.exchange_integral
#check SK.hybrid_difference
#print axioms SK.hybrid_difference
