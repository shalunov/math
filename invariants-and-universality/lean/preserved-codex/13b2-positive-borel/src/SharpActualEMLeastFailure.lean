import SharpActualEMEveryLength
import SharpActualEMSliceTruth
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {B i U O C E S d g x y : V.obj}

def sharpEMLeastFailure (V : ZFCModel.{0}) (U O S d g y : V.obj) : Prop :=
  V.mem y U ∧ ¬ sharpEMInst V U S d g y ∧
    ∀ z, V.mem z U → ¬ sharpEMInst V U S d g z → y = z ∨ V.atPair O y z

private theorem emFailureMinima (cut : sharpEMCutFrame V B i U O C E S) :
    sharpEMMinima V U O := by
  obtain ⟨⟨oi,_,_,hist,rfl,rfl,_⟩,_⟩ := cut
  exact sharp_actual_em_ticket_cap_minima oi hist

/-- Separate the failed instances using the actual terminal graph
of this frame, then minimize in the cut's own canonical order. -/
theorem sharp_actual_em_least_failure (G : SharpEMDecoder V)
    (cut : sharpEMCutFrame V B i U O C E S) (dc : V.mem d G.C)
    (gm : V.Map g V.omega U) (bad : ∃ x, V.mem x U ∧ ¬ sharpEMInst V U S d g x) :
    ∃ y, sharpEMLeastFailure V U O S d g y := by
  obtain ⟨_,_,_,R,_,reader⟩ := sharp_actual_em_slice_reader G cut.2
  obtain ⟨X,r⟩ := V.cut U (push R (V.env (V.ordered d g)))
    (fun s => ¬ V.atPair (s 1) (s 2) (s 0)) (by int16410)
  change ∀ z, V.mem z X ↔ V.mem z U ∧ ¬ V.atPair R (V.ordered d g) z at r
  have spec (z : V.obj) : V.mem z X ↔ V.mem z U ∧ ¬ sharpEMInst V U S d g z :=
    (r z).trans (and_congr_right fun zu => not_congr (reader.inst _ _ _ dc gm zu))
  obtain ⟨x,xu,nx⟩ := bad
  obtain ⟨y,yX,least⟩ := (emFailureMinima cut).2 X (fun _ h => ((spec _).mp h).1)
    ⟨x,(spec x).mpr ⟨xu,nx⟩⟩
  obtain ⟨yu,ny⟩ := (spec y).mp yX
  exact ⟨y,yu,ny,fun z zu nz => least z ((spec z).mpr ⟨zu,nz⟩)⟩

theorem sharp_actual_em_failure_unique (cut : sharpEMCutFrame V B i U O C E S)
    (h : sharpEMLeastFailure V U O S d g x) (k : sharpEMLeastFailure V U O S d g y) :
    x = y := by
  rcases h.2.2 _ k.1 k.2.1 with eq|xy
  · exact eq
  rcases k.2.2 _ h.1 h.2.1 with eq|yx
  · exact eq.symm
  · exact ((emFailureMinima cut).1 _ _ h.1 k.1 xy yx).elim

end IU13B2.Dyadic.InternalTree.Loom
