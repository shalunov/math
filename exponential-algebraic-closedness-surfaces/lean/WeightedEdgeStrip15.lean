module
public import WeightedBranchEnergy15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical
namespace EAC.ResultI.Weighted15.Fan
variable {n:ℕ} {I:Type*} [Fintype I] [Nonempty I]
def score (A:I→Vec n→L[ℂ]ℂ) (a:I→ℝ) (i:I) (x:Vec n) (s:ℝ):ℝ:=(A i x).im+a i*s
def tieTime (A:I→Vec n→L[ℂ]ℂ) (a:I→ℝ) (i j:I) (x:Vec n):ℝ:=-((A i x).im-(A j x).im)/(a i-a j)

theorem tieTime_cont (A:I→Vec n→L[ℂ]ℂ) (a:I→ℝ) (i j:I):Continuous (tieTime A a i j):=by unfold tieTime;fun_prop
theorem score_displace (A:I→Vec n→L[ℂ]ℂ) (a:I→ℝ) (i:I) (x:Vec n) (t:ℂ):
    imaginary (displace A a) i (timePair t x)=score A a i x t.im:=by
  change (displace A a i (timePair t x)).im=_;simp [displace_apply,score,Complex.mul_im]
theorem tied_score (A:I→Vec n→L[ℂ]ℂ) (a:I→ℝ) {i j:I} (ij:a i≠a j) (x:Vec n):
    score A a i x (tieTime A a i j x)=score A a j x (tieTime A a i j x):=by
  unfold score tieTime;field_simp [sub_ne_zero.mpr ij];ring

/-- Uniformly near the moving edge on an actual imaginary-time strip. Tied
non-vertices on the Newton edge are allowed; the edge need not be simplicial
in the chosen exponent list. -/
theorem edge_strip {A:I→Vec n→L[ℂ]ℂ} {a:I→ℝ} {i j:I} (ij:a i≠a j) (x₀:Vec n)
    (face:∀k,score A a k x₀ (tieTime A a i j x₀)<score A a i x₀ (tieTime A a i j x₀) ∨
      ∃θ:ℝ,∀x s,score A a k x s=(1-θ)*score A a i x s+θ*score A a j x s):
    ∃c:ℝ,0<c ∧ ∀ᶠ x in 𝓝 x₀,∀(ε:ℝ) (_:0<ε) (t:ℂ),|t.im-tieTime A a i j x|≤ε→
      (∀k,imaginary (displace A a) k (timePair t x)≤ imaginary (displace A a) i (timePair t x)+c*ε) ∧
      (∀k,imaginary (displace A a) k (timePair t x)≤ imaginary (displace A a) j (timePair t x)+c*ε):=by
  let τ:=tieTime A a i j
  have cc (k:I):Continuous fun x=>score A a k x (τ x):=(Complex.continuous_im.comp (A k).continuous).add ((tieTime_cont A a i j).const_mul _)
  have all (k:I):∀ᶠx in 𝓝 x₀,score A a k x (τ x)≤score A a i x (τ x):=by
    rcases face k with h|⟨r,hr⟩
    · exact ((cc k).continuousAt.eventually_lt (cc i).continuousAt h).mono fun _ h=>h.le
    · apply Eventually.of_forall;intro x;rw [hr x (τ x),←tied_score A a ij x];apply le_of_eq;ring
  let c:=1+∑k, (|a k-a i|+|a k-a j|)
  have sn:0≤∑k, (|a k-a i|+|a k-a j|):=Finset.sum_nonneg fun _ _=>add_nonneg (abs_nonneg _) (abs_nonneg _)
  refine ⟨c,by dsimp [c];linarith,?_⟩
  filter_upwards [eventually_all.mpr all] with x hx
  intro ε ep t ht
  have b (k:I):|a k-a i|+|a k-a j|≤∑k, (|a k-a i|+|a k-a j|):=Finset.single_le_sum (f:=fun k=>|a k-a i|+|a k-a j|) (fun k _=>add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ k)
  have go (k m:I) (base:score A a k x (τ x)≤score A a m x (τ x)) (vel:|a k-a m|≤c):
      imaginary (displace A a) k (timePair t x)≤ imaginary (displace A a) m (timePair t x)+c*ε:=by
    rw [score_displace,score_displace]
    have ab:=mul_le_mul vel ht (abs_nonneg _) (show 0≤c by dsimp [c];linarith)
    rw [←abs_mul] at ab
    have s:=(le_abs_self _).trans ab
    dsimp [score] at base ⊢;nlinarith
  constructor <;>intro k
  · apply go k i (hx k);dsimp [c];linarith [b k,abs_nonneg (a k-a j)]
  · apply go k j ((hx k).trans_eq (tied_score A a ij x));dsimp [c];linarith [b k,abs_nonneg (a k-a i)]
end EAC.ResultI.Weighted15.Fan
end
