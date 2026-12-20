module
public import SKRPositive

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {Γ β a b t s u v y q : ℝ} {X D : Kern}
variable {hb : 0 < β} {w : GridSpace β}
variable {P T : Type} [MeasurableSpace P] [MeasurableSpace T]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1100000
open scoped BoundedContinuousFunction
open ScalarCascade
variable {hg : 0 ≤ Γ} {N : ℕ → ℕ} {i : ∀ k, Fin (N k)} {ρ : ProbabilityMeasure CloneRetained}
variable {ν : ProbabilityMeasure (GridSpace β)}
variable {d m n : ℕ}

variable {x : CloneRetained} {j a : ℕ} {p : ℕ → ℕ}

def keyedTest (b : Bool) (K : FullBlocks → CloneMomentKey) (x : CloneRetained) :=
  labelMoment b (K x.1) x

theorem keyed_measurable (b : Bool) (K : FullBlocks → CloneMomentKey)
    (h : ∀ k, MeasurableSet {A | K A = k}) : Measurable (keyedTest b K) := by
  intro U u
  have e : keyedTest b K ⁻¹' U = ⋃ k, Prod.fst ⁻¹' {A | K A = k} ∩ labelMoment b k ⁻¹' U := by
    ext x
    rw [Set.mem_iUnion]
    exact ⟨fun hx => ⟨_,rfl,hx⟩,by rintro ⟨k,hk,p⟩; change K x.1 = k at hk; subst k; exact p⟩
  rw [e]
  exact MeasurableSet.iUnion fun k => (measurable_fst (h k)).inter ((label_cont b k).measurable u)

theorem keyed_conditional (ρ : ProbabilityMeasure CloneRetained) (b : Bool)
    (K : FullBlocks → CloneMomentKey) (h : ∀ k, MeasurableSet {A | K A = k}) :
    ρ.toMeasure[keyedTest b K | blockField] =ᵐ[ρ.toMeasure]
    fun x => ρ.toMeasure[labelMoment b (K x.1) | blockField] x := by
  have e := keyed_measurable b K h
  have t : Integrable (keyedTest b K) ρ.toMeasure :=
    (integrable_const (1:ℝ)).mono' e.aestronglyMeasurable
      (.of_forall fun x => (Real.norm_eq_abs _).trans_le (label_cap b _ x))
  have q (k : CloneMomentKey) : Integrable (labelMoment b k) ρ.toMeasure :=
    (integrable_const (1:ℝ)).mono' (label_cont b k).aestronglyMeasurable
      (.of_forall fun x => (Real.norm_eq_abs _).trans_le (label_cap b k x))
  have c := fun k => condExp_prod_ae_eq_integral_condDistrib
    (X:=Prod.fst) (Y:=Prod.snd) measurable_fst measurable_snd.aemeasurable
    (label_cont b k).stronglyMeasurable (q k)
  filter_upwards [condExp_prod_ae_eq_integral_condDistrib
    (X:=Prod.fst) (Y:=Prod.snd) measurable_fst measurable_snd.aemeasurable e.stronglyMeasurable t,
    ae_all_iff.mpr c] with x g v
  exact g.trans (v (K x.1)).symm

def hitKey (hb : 0 < β) (j n : ℕ) (l : Fin m → Fin d) (A : FullBlocks) : CloneMomentKey :=
  cloneGlobalMomentKey (hitScan hb j d n A) l

theorem hit_key_measurable (hb : 0 < β) (j n : ℕ) (l : Fin m → Fin d) (k : CloneMomentKey) :
    MeasurableSet {A | hitKey hb j n l A = k} := by
  have e : {A | hitKey hb j n l A = k} = ⋃ (r : Fin d ↪ ℕ) (_ : cloneGlobalMomentKey r l = k),
      {A | hitScan hb j d n A = r} := by
    ext A
    simp only [Set.mem_iUnion,Set.mem_ofPred_eq,hitKey]
    exact ⟨fun h => ⟨_,h,rfl⟩,by rintro ⟨r,p,e⟩; rw [e,p]⟩
  have : Countable (Fin d ↪ ℕ) := Function.Injective.countable
    (f:=fun r : Fin d ↪ ℕ => (r : Fin d → ℕ)) (fun _ _ h => Function.Embedding.ext (congrFun h))
  rw [e]
  exact MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun _ => hit_scan_measurable hb j d n r

def hitAverage (hb : 0 < β) (ρ : ProbabilityMeasure CloneRetained) (j : ℕ)
    (l : Fin m → Fin d) (b : Bool) (n : ℕ) :=
  ρ.toMeasure[keyedTest b (hitKey hb j n l) | blockField]

theorem adaptive_identity (h : retainedAlong hg hb N i ρ) (j n : ℕ) (l : Fin m → Fin d) :
    ∀ᵐ x ∂ρ.toMeasure, ∀ b, hitAverage hb ρ j l b n x = restoredMean ρ x (hitKey hb j n l x.1) := by
  apply ae_all_iff.mpr
  intro b
  filter_upwards [keyed_conditional ρ b _ (hit_key_measurable hb j n l),
    ae_all_iff.mpr (conditional_all_blocks h)] with x u v
  cases b
  · exact u.trans (v _).symm
  exact u

-- REPORTS
end SK
end
end
#check SK.keyed_measurable
#print axioms SK.keyed_measurable
#check SK.keyed_conditional
#print axioms SK.keyed_conditional
#check SK.hit_key_measurable
#print axioms SK.hit_key_measurable
#check SK.adaptive_identity
#print axioms SK.adaptive_identity
