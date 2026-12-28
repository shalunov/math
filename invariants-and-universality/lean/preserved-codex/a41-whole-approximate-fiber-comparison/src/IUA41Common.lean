import IUA41Degrees
import IU1071Corrected

noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal Classical
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
namespace IUA41


open IU1071Corrected

abbrev Addresses := ℕ ≃ ℤ × PhysicalColumnGroup

def mask (e : Addresses) (b : Cantor) := physicalRosterMask e (physicalRosterInitialMask b)

/-- Oracle substitution, by induction on genuine recursive-in programs. -/
theorem substitute {O Q : Set (ℕ →. ℕ)} {f : ℕ →. ℕ}
    (h : Nat.RecursiveIn O f) (hq : ∀ g ∈ O, Nat.RecursiveIn Q g) :
    Nat.RecursiveIn Q f := by
  induction h with
  | zero => exact .zero
  | succ => exact .succ
  | left => exact .left
  | right => exact .right
  | oracle g hg => exact hq g hg
  | pair _ _ ihf ihg => exact .pair ihf ihg
  | comp _ _ ihf ihg => exact .comp ihf ihg
  | prec _ _ ihf ihg => exact .prec ihf ihg
  | rfind _ ih => exact .rfind ih

/-- The two roots are jointly simulable by a single representative of
a common degree. No reduction is required between unrelated slots. -/
theorem root_decode {x z d b : Cantor} {P : ℕ →. Bool}
    (hx : ActualTuringLe x d) (hz : ActualTuringLe z d)
    (hP : Nat.RecursiveIn (rootPairOracleBank (tape x) (tape z))
      (fun m => (P m).map Bool.toNat)) (hb : ∀ m, b m ∈ P m) : ActualTuringLe b d := by
  have h := substitute (Q := tapeOracle d) hP (fun g hg => by
    rcases (show g = (fun i => Part.some (tape x i)) ∨
      g = (fun i => Part.some (tape z i)) from hg) with rfl | rfl
    · exact hx
    · exact hz)
  have he : (fun n => (P n).map Bool.toNat) = (fun n => Part.some ((b n).toNat)) := by
    funext n
    apply Part.eq_some_iff.mpr
    rw [Part.mem_map_iff]
    exact ⟨b n,hb n,rfl⟩
  rw [he] at h
  exact h

theorem tag_reduce {k : ℕ} (e : Addresses) (y : Cantor × Fin k → Cantor)
    (tag : Cantor × Fin k → ℕ) (p : Cantor × Fin k) {d : Cantor}
    (h : ActualTuringLe (y p) d) : ActualTuringLe (tagged e y tag p) d :=
  (taggedPhysicalRecord_relative_iff (O := tapeOracle d) _ _ _).mpr h

/-- Changed-list readout. For each fixed b, a.s. every common degree
computes b. The two lists may differ, be disjoint, or have repetitions.
Only the child condition below concerns shuffled lists. -/
theorem common_entry {k : ℕ} (e : Addresses) (b : Cantor)
    (G : Set Cantor) (hG : MeasurableSet G) (hG0 : fairHaar Gᶜ = 0)
    (y : Cantor × Fin k → Cantor)
    (hy : Measurable (fun p : {p : Cantor × Fin k // p.1 ∈ G} => y p.val))
    (hfib : ∀ q : Cantor, {p : Cantor × Fin k | p.1 ∈ G ∧ y p = q}.Countable)
    (child : ∀ᵐ w ∂fairHaar, ∀ (i : Fin k) (s : PhysicalLetter), ∃ j,
      ActualTuringLe (y (physicalFreeGroupChild e s w, j)) (y (w,i))) :
    ∀ᵐ w ∂fairHaar, ∀ i j, actualDegree (y (w,i)) = actualDegree (y (mask e b w,j)) →
      ActualTuringLe b (y (w,i)) := by
  by_cases hk : 0 < k
  swap
  · exact Eventually.of_forall fun _ i => (hk (Nat.zero_le i.val |>.trans_lt i.isLt)).elim
  let s : Fin 64 ≃ PhysicalLetter := physicalLetterDigits.symm
  obtain ⟨tag,_,_,_,_,oracle⟩ := printed_finite_readout_10_7_1 hk e s G hG hG0 y hy hfib
  have read : ∀ᵐ w ∂fairHaar, ∀ (i : Fin k) (t : Fin 64),
      ∃ (j : ℕ) (a : Fin k), ∀ m : ℕ,
        Evaluates (tape (y (w,i))) (exprAt j) m (y (physicalFreeGroupChild e (s t) w,a) m).toNat := by
    filter_upwards [child] with w hw
    intro i t
    obtain ⟨a, ha⟩ := hw i (s t)
    obtain ⟨c,hc⟩ := (compilesTape_iff_actual_recursiveIn _ _).mpr ha
    exact ⟨exprIndex c, a, by rw [exprAt_index]; exact hc⟩
  apply ae_of_arbitrary_small_decoder_failure fairHaar _ (ε₀ := 1 / 32) (by norm_num)
  intro ε hε hε'
  have lt : ENNReal.ofReal ε < 1 / 32 := by
    have e32 : ENNReal.ofReal (1 / 32 : ℝ) = 1 / 32 := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    rw [← e32]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hε'
  obtain ⟨n,T,hr,hs⟩ := oracle exprAt read _ (ENNReal.ofReal_pos.mpr hε) lt
  obtain ⟨E,_,hE,ok⟩ := hs (physicalRosterInitialMask b)
  refine (measure_mono ?_).trans hE
  intro w hw
  by_contra hwE
  apply hw
  intro i j common
  let x := tagged e y tag (w,i)
  let z := tagged e y tag (mask e b w,j)
  exact root_decode (x := x) (z := z)
    (tag_reduce e y tag _ (ActualTuringLe.refl _)) (tag_reduce e y tag _ (eq_le common.symm))
    (hr x z) (fun m => by
      simpa only [x,z,mask,physicalRosterInitialMask_bits] using (ok w hwE).2.2 i j m)

end IUA41
