import IUA41Words
import Mathlib.MeasureTheory.Measure.Prod

noncomputable section
open InvariantsUniversality.JPCube (Cantor fairHaar boolXor)
attribute [local instance] boolXor
namespace IUA41


open MeasureTheory Filter
open InvariantsUniversality.JPCube (fairHaar_translate)

abbrev pairHaar := fairHaar.prod fairHaar
abbrev tripleHaar := fairHaar.prod pairHaar

namespace Shear

theorem translate_haar (b : Cantor) :
    MeasurePreserving (fun x => x + b) fairHaar fairHaar := by
  refine ⟨(continuous_id.add continuous_const).measurable, ?_⟩
  rw [show (fun x => x + b) = (fun x => b + x) by funext; apply add_comm]
  exact fairHaar_translate b

theorem first_haar {f : Cantor × Cantor → Cantor} (hf : Continuous f) :
    MeasurePreserving (fun v : Triple => (v.1 + f v.2, v.2)) tripleHaar tripleHaar := by
  have s := (MeasurePreserving.id pairHaar).skew_product
    (μc := fairHaar) (μd := fairHaar) (g := fun b x => x + f b)
    (continuous_snd.add (hf.comp continuous_fst)).measurable
    (Eventually.of_forall fun b => (translate_haar (f b)).map_eq)
  exact Measure.measurePreserving_swap.comp (s.comp Measure.measurePreserving_swap)

def rot (v : Triple) : Triple := (v.2.1,v.2.2,v.1)

theorem rot_haar : MeasurePreserving rot tripleHaar tripleHaar :=
  (measurePreserving_prodAssoc fairHaar fairHaar fairHaar).comp
    Measure.measurePreserving_swap

theorem swap_haar : MeasurePreserving swapXY tripleHaar tripleHaar :=
  rot_haar.comp (rot_haar.comp ((MeasurePreserving.id fairHaar).prod
    Measure.measurePreserving_swap))

variable {f : Cantor → Cantor} (hf : Continuous f)
include hf

theorem xy_haar : MeasurePreserving (xy f) tripleHaar tripleHaar :=
  first_haar (hf.comp continuous_fst)

theorem xz_haar : MeasurePreserving (xz f) tripleHaar tripleHaar :=
  first_haar (hf.comp continuous_snd)

theorem yz_haar : MeasurePreserving (yz f) tripleHaar tripleHaar :=
  (rot_haar.comp rot_haar).comp ((xy_haar hf).comp rot_haar)

theorem zx_haar : MeasurePreserving (zx f) tripleHaar tripleHaar :=
  rot_haar.comp ((xy_haar hf).comp (rot_haar.comp rot_haar))

theorem yx_haar : MeasurePreserving (yx f) tripleHaar tripleHaar :=
  (rot_haar.comp rot_haar).comp ((xz_haar hf).comp rot_haar)

theorem zy_haar : MeasurePreserving (zy f) tripleHaar tripleHaar :=
  rot_haar.comp ((xz_haar hf).comp (rot_haar.comp rot_haar))

end Shear
end IUA41
