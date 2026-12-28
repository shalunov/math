/-
Pull the positive-mass cell back to ordinary fair bits. The fixed
permutations and their inverses can be charged to the cone base.
This is sufficient because the code of the first player's strategy
and its auxiliary parameters may be enlarged before playing.
-/
import IU42Atoms

open Set MeasureTheory IUA42.IntervalGame
open InvariantsUniversality.JPCube
open InvariantsUniversality.SmoothFiber9416.SteiferActualColumns
set_option autoImplicit false
noncomputable section
namespace IUA42.Round

def packBits (z : LogicalColumnTape) : Tape := z ∘ logicalHaarIndex.symm
theorem packBits_meas : Measurable packBits :=
  Measurable.of_eval fun i => measurable_pi_apply (logicalHaarIndex.symm i)

@[simp] theorem pack_unpacked (r : Tape) : packBits (unpackLogicalHaarBits r) = r := by
  funext i
  simp [packBits,unpackLogicalHaarBits]

def shuffle (s : Fin 64) : Equiv.Perm ℕ :=
  (logicalHaarIndex.symm.trans (steiferColumnAddressShuffle s)).trans logicalHaarIndex

theorem packed_child (z : LogicalColumnTape) (s : Fin 64) :
    packBits (logicalShuffledChild s z) = packBits z ∘ shuffle s := by
  funext i
  simp [packBits,shuffle,logicalShuffledChild,logicalHaarCoordinateReindex]

theorem concentration {h : Tape → SeqNat} (hh : Measurable h) (hd : BoundedDiff h) :
    ∃ d, ∀ a, Red d a → ∃ c : SeqNat, ∃ D : Set Tape, 0 < fairHaar.real D ∧
      ∀ r ∈ D, Late fun m => Near (width m) (h (join a r) m) (c m) := by
  choose p hp using fun i => perm_base (shuffle i)
  obtain ⟨d,hd'⟩ := upper_countable p
  refine ⟨d,fun a ha => ?_⟩
  let g := fun z => h (join a (packBits z))
  have hg : Measurable g := hh.comp (measurable_join measurable_const packBits_meas)
  have hs (s : Fin 64) : Measurable (logicalShuffledChild s) :=
    logicalHaarCoordinateReindex_measurable _
  have hdiff (z : LogicalColumnTape) (s : Fin 64) :
      ∃ K, ∀ m, Near K (g z m) (g (logicalShuffledChild s z) m) := by
    have he := hp s a (red_trans (hd' s) ha) (packBits z)
    unfold g
    rw [packed_child]
    exact hd ⟨he.2,he.1⟩
  obtain ⟨Q,hQ,hnear,R,hR,hr,hst⟩ := stable_tail actualLogicalHaar hg hs hdiff
  obtain ⟨D,hD,hpos,q,hq⟩ := atom hQ (gap_of_stability hR hr hst)
  refine ⟨fun m => q m * width m,unpackLogicalHaarBits ⁻¹' D,?_,?_⟩
  · rw [measureReal_def,← Measure.map_apply unpackLogicalHaarBits_measurable hD]
    exact hpos
  · intro r hr'
    refine (hnear (unpackLogicalHaarBits r)).mono ?_
    intro m hm
    simpa only [g,pack_unpacked,hq _ hr' m] using hm

end IUA42.Round
