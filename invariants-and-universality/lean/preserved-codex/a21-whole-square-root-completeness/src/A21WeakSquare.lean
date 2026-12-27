import A21WeakTorus

open Set Filter MeasureTheory Function
open scoped ENNReal Topology
noncomputable section
namespace A21Weak

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

def AESquare (μ : Measure X) (f : X → X) : Prop :=
  ∃ S : X → X, MeasurePreserving S μ μ ∧ (fun x => S (S x)) =ᵐ[μ] f

theorem aeSquare_transport {μ : Measure X} {ν : Measure Y} {f : X → X}
    (hf : MeasurePreserving f μ μ) {e : X → Y} {q : Y → X}
    (he : MeasurePreserving e μ ν) (hq : MeasurePreserving q ν μ)
    (heq : LeftInverse e q) (hqe : (fun x => q (e x)) =ᵐ[μ] id) :
    AESquare ν (e ∘ f ∘ q) ↔ AESquare μ f := by
  constructor
  · rintro ⟨S,hS,hsq⟩
    refine ⟨q ∘ S ∘ e, hq.comp (hS.comp he), ?_⟩
    have hh := he.quasiMeasurePreserving.ae hsq
    have hfqe := hf.quasiMeasurePreserving.ae hqe
    filter_upwards [hh,hqe,hfqe] with x hx hqx hqfx
    change S (S (e x)) = e (f (q (e x))) at hx
    change q (e x) = x at hqx
    change q (e (f x)) = f x at hqfx
    change q (S (e (q (S (e x))))) = f x
    rw [heq,hx,hqx,hqfx]
  · rintro ⟨S,hS,hsq⟩
    refine ⟨e ∘ S ∘ q, he.comp (hS.comp hq), ?_⟩
    have hh := hq.quasiMeasurePreserving.ae hsq
    have hm := (hS.comp hq).quasiMeasurePreserving.ae hqe
    filter_upwards [hh,hm] with y hy hmy
    change S (S (q y)) = f (q y) at hy
    change q (e (S (q y))) = S (q y) at hmy
    change e (S (q (e (S (q y))))) = e (f (q y))
    rw [hmy,hy]

end A21Weak

