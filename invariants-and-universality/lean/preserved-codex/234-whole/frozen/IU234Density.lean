import IU234Transfer

/-! Frozen density and rank inputs. This file only consumes the public §2.3.1
category criterion on the actual coordinate reductions needed by §2.3.4. -/
open Set Function Topology Filter
open InvariantsUniversality.ThirdPower InvariantsUniversality.PrimeExtension
open InvariantsUniversality.Resampling
noncomputable section
namespace IU234
universe u v
open scoped Classical

def densityZero (S : Set ℕ) := Tendsto (fun n : ℕ =>
    (((Finset.range n).filter (fun i => i ∈ S)).card : ℝ) / n) atTop (𝓝 0)

def Ed (x y : Tape) := densityZero {i | x i ≠ y i}

def harmonic : Weights where
  w := fun k => 1 / ((k : ℝ) + 1)
  pos := fun k => by positivity
  small := tendsto_one_div_add_atTop_nhds_zero_nat
  large := Real.tendsto_sum_range_one_div_nat_succ_atTop

abbrev E2 := Ew harmonic

/-- The extension obstruction is on codes of actual ideals. The embedding input
contains no observations, products, competitors, or claims of erasure. -/
structure DensityDock where
  I : BitIdeal ℕ
  membership : ∀ S, S ∈ I.sets ↔ densityZero S
  finite : I.ContainsFinite
  noExtension : NoProperExtension I .sigma 3
  embedding : ∀ C ∈ residual Tape, ∃ h, Copy Ed C h

theorem density_products (d : DensityDock) : Erases.{u,v} Ed SigmaProduct := by
  intro I _ F P a ha hom C hC
  let : PolishSpace Bool := inferInstance
  have one (i : I) (k : (P i).K) :
      OneClass (residual Tape) (fun x => (P i).q (a i x) k) ((P i).D k).rel := by
    have m : Measurable (fun z => (P i).q z k) :=
      (measurable_pi_apply k).comp (P i).borel
    apply (category_criterion (fun _ => Bool) d.finite).mpr d.noExtension
      ((P i).D k).X _ _ (baire_post (ha i) m) _ ((P i).D k).eqv ((P i).rank k)
    intro x y he
    exact ((P i).red _ _).mp (hom i x y ((d.membership _).mp he)) k
  choose z hz using fun i k => show ∃ t, ∀ᶠ x in residual Tape,
    ((P i).D k).rel t ((P i).q (a i x) k) from one i k
  have joint : ∀ᶠ x in residual Tape, ∀ i k, ((P i).D k).rel (z i k) ((P i).q (a i x) k) :=
    eventually_countable_forall.mpr fun i => eventually_countable_forall.mpr fun k => hz i k
  obtain ⟨h,cont,inj,red,ran⟩ := d.embedding _ (inter_mem hC joint)
  refine ⟨h,⟨cont,inj,red,fun x => (ran x).1⟩,fun i x y => ((P i).red _ _).mpr fun k => ?_⟩
  exact ((P i).D k).eqv.trans (((P i).D k).eqv.symm ((ran x).2 i k)) ((ran y).2 i k)

abbrev Word (k : ℕ) := Fin (2^k) → Bool
def blocks (x : Tape) (k : ℕ) : Word k := fun i => x (2^k - 1 + i.val)
def hamming (k : ℕ) (x y : Word k) : ℝ :=
  ((Finset.univ.filter fun i => x i ≠ y i).card : ℝ) / (2 : ℝ)^k

/-- Only graph and dyadic representation facts used for the identity competitors.
The metric must be the normalized Hamming metric on the specified finite words. -/
structure GraphDock where
  harmonicEquivalence : Equivalence E2
  harmonicRank : PrimeSigma 2 {p : Tape × Tape | E2 p.1 p.2}
  densityBorel : MeasurableSet {p : Tape × Tape | Ed p.1 p.2}
  met : ∀ k, MetricSpace (Word k)
  normalized : ∀ k x y, @dist _ (met k).toDist x y = hamming k x y
  polish : ∀ k, @PolishSpace (Word k) (met k).toUniformSpace.toTopologicalSpace
  borel : ∀ k, @BorelSpace (Word k) (met k).toUniformSpace.toTopologicalSpace _
  measurable : Measurable blocks
  dyadic : ∀ x y, Ed x y ↔ Tendsto (fun k => hamming k (blocks x k) (blocks y k)) atTop (𝓝 0)

end IU234
