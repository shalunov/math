module
public import IU1183HilbertExtend
public import IU1183Unknot
@[expose] public section
open Set Function Topology TopologicalSpace Filter Metric
open scoped Cardinal lp
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
universe w u v
set_option maxHeartbeats 1200000

namespace Tube
variable {Y : Type u} [TopologicalSpace Y] {E : Type u} [NormedAddCommGroup E]

/-- Translate the two storage coordinates independently over each base point. -/
def translate (f : Y → E × E) (hf : Continuous f) :
    (Y × (E × E)) ≃ₜ (Y × (E × E)) where
  toFun p := (p.1,p.2 + f p.1)
  invFun p := (p.1,p.2 - f p.1)
  left_inv p := Prod.ext rfl (add_sub_cancel_right _ _)
  right_inv p := Prod.ext rfl (sub_add_cancel _ _)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Write a code for y into the spare coordinate, move y to g(y,h)
using that code and h as fixed parameters, then erase both coordinates
by extension from the closed graph image. -/
theorem move_graph [MetrizableSpace Y] {I : Type u}
    (g : Y × ℓ²(I,ℝ) → Y) (hg : IsClosedEmbedding g)
    (b : Y → ℓ²(I,ℝ)) (hb : IsClosedEmbedding b) (hx : MetricExtensor.{u} Y)
    (R : Set (Y × Y)) (M : Y → Y → Y → Y)
    (cm : Continuous fun p : Y × Y × Y => M p.1 p.2.1 p.2.2)
    (mi : ∀ x y, Involutive (M x y)) (me : ∀ x y, M x y x = y)
    (mc : ∀ x h z, (z,M x (g (x,h)) z) ∈ R) (d : ℓ²(I,ℝ) × ℓ²(I,ℝ)) :
    ∃ T : (Y × ℓ²(I,ℝ) × ℓ²(I,ℝ)) ≃ₜ (Y × ℓ²(I,ℝ) × ℓ²(I,ℝ)),
      (∀ p : Y × ℓ²(I,ℝ), T (p.1,p.2,0) = (g p,d)) ∧ (∀ z, (z.1,(T z).1) ∈ R) := by
  let H := ℓ²(I,ℝ)
  obtain ⟨r,hr,re⟩ := hx.retraction hb
  obtain ⟨f,hf,ef⟩ := hilbert_extend hg Prod.snd continuous_snd
  obtain ⟨l,hl,el⟩ := hilbert_extend hg (b ∘ Prod.fst) (hb.continuous.comp continuous_fst)
  let A := translate (fun y => ((0:H),b y)) (continuous_const.prodMk hb.continuous)
  let B := translate (fun y => d - (f y,l y)) (continuous_const.sub (hf.prodMk hl))
  let F (p : Y × H × H) : Y × H × H :=
    (M (r p.2.2) (g (r p.2.2,p.2.1)) p.1,p.2)
  have cF : Continuous F := by
    have cr : Continuous (fun p : Y × H × H => r p.2.2) := hr.comp continuous_snd.snd
    exact (cm.comp (cr.prodMk ((hg.continuous.comp
      (cr.prodMk continuous_snd.fst)).prodMk continuous_fst))).prodMk continuous_snd
  have inv : Involutive F := fun p => Prod.ext (mi _ _ _) rfl
  let J : (Y × H × H) ≃ₜ (Y × H × H) :=
    { toFun := F, invFun := F, left_inv := inv, right_inv := inv,
      continuous_toFun := cF, continuous_invFun := cF }
  refine ⟨(A.trans J).trans B,?_,fun z => mc (r (A z).2.2) (A z).2.1 z.1⟩
  rintro ⟨y,h⟩
  have eA : A (y,h,0) = (y,h,b y) :=
    Prod.ext rfl (Prod.ext (add_zero _) (zero_add _))
  have ej : J (y,h,b y) = (g (y,h),h,b y) := by
    refine Prod.ext ?_ rfl
    change M (r (b y)) (g (r (b y),h)) y = _
    rw [re,me]
  change B (J (A (y,h,0))) = _
  rw [eA,ej]
  refine Prod.ext rfl ?_
  change (h,b y) + (d - (f (g (y,h)),l (g (y,h)))) = d
  rw [ef,el]
  exact add_sub_cancel _ _
#print axioms move_graph
end Tube
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end

