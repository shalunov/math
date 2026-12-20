module
public import SKLiveLaw

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {β Γ γ : ℝ} {a : ℕ → ℝ} {K D : Kern}
variable {V : History n → ℝ} {ι : Type} [Fintype ι]

def insertMark (β : ℝ) (X : Kern) (z : Duo n 1) := localMark β X z.2
def fixedGain (Γ β : ℝ) (X : Kern) (V : History n → ℝ) :=
  sameLog Γ β X V (insertMark β X) (rowLoad β) -
  sameLog Γ β X V (fun _ => 0) (missingPart β)

theorem row_weight (hn : 0 < n) (β : ℝ) (X : Kern) (g : Fin n → ℝ)
    (p : History n) (q : History 1) :
    gScore (insertMark β X) (rowLoad β) 1 (renorm 1) g (p,q) =
      (∑ i, g i * rowLoad β i (p,q)) -
        β^2*cavityAmp n^2/2 * inner ℝ (Qblock β p) (Qblock β q) +
        inner ℝ X (Qblock β q) := by
  simp only [gScore,renorm,Pi.one_apply,one_mul,Finset.sum_add_distrib,
    ← Finset.mul_sum,row_cov hn,insertMark,localMark,Nat.cast_one,Qblock]
  ring

theorem restore_weight (hn : 0 < n) (β : ℝ) (g : Sample n) (p : History n) (q : History 1) :
    gScore (fun _ => 0) (missingPart β) 1 (renorm 1) g (p,q) =
      (∑ i, g i * missingPart β i (p,q)) - cavityAmp n^2*β^2/4 * ‖Qblock β p‖^2 := by
  simp only [gScore,renorm,Pi.one_apply,one_mul,Finset.sum_add_distrib,
    ← Finset.mul_sum,missing_dot hn,Qblock]
  ring

theorem live_tame (β : ℝ) (i : Bond n) : Tame (livePart β i) :=
  pair_tame (r:=@Prod.fst (History n) (History 1)) (f:=scaledSite β i) (scaled_tame β i) measurable_fst

theorem restore_tame (β : ℝ) (i : Bond n) : Tame (missingPart β i) :=
  tame_mul (tame_const _) (pair_tame (site_tame β i) measurable_fst)

theorem insert_tame (n : ℕ) (β : ℝ) (X : Kern) : Tame (insertMark (n:=n) β X) :=
  pair_tame (r:=@Prod.snd (History n) (History 1)) (f:=localMark β X) (local_tilt_tame ..) measurable_snd

theorem same_field_gain (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    (X : Kern) (v : Tame V) {d : Duo n 1 → ℝ} (m : Tame d)
    {G : ι → Duo n 1 → ℝ} (w : ∀ i, Tame (G i)) :
    wickValue (freePair n 1 Γ β) (fun z => tiltedBase β X V z.1 + d z)
      (Sum.elim (livePart β) G) =
    wickValue (freePair n 1 Γ β) (fun z => tiltedBase β X V z.1) (livePart β) +
      sameLog Γ β X V d G := by
  have := pair_prob hg hb n 1
  rw [wick_ratio (pair_tame (r:=@Prod.fst (History n) (History 1)) (tiltedBase_tame v β X)
    measurable_fst) (live_tame β) m w,same_log hg hb hn X v m w]

-- REPORTS
end SK
end
end
#check SK.row_weight
#print axioms SK.row_weight
#check SK.restore_weight
#print axioms SK.restore_weight
#check SK.live_tame
#print axioms SK.live_tame
#check SK.restore_tame
#print axioms SK.restore_tame
#check SK.insert_tame
#print axioms SK.insert_tame
#check SK.same_field_gain
#print axioms SK.same_field_gain
