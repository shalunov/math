import Solution.Witness
import Solution.Repair
import Solution.Facets
import Solution.NormBound
import Solution.NormBits
import Solution.Dimensions

/-! ## A sample-only predictor using bounded projections in both loops -/
open Finset Cube.Stat
namespace Cube.Fit.Norm
variable {I V : Type} [DecidableEq V] [Fintype V] [Fintype I] [DecidableEq I]
  {A : I → Finset V} {v t p q : I → ℚ} {k : ℚ} {vs : List V} {js : List I}

def compute (vs : List V) (js : List I) (A : I → Finset V) (v t q : I → ℚ) :=
  Descent.run (facets vs js A v t q) (precision V) (K V t)
    (Descent.limit (X V t) (K V t)) (fun _ => 0)

theorem compute_lp (hv : ∀ i, i ∈ vs) (hj : ∀ j, j ∈ js) (g : Good A (realVec v))
    (w : Scales (realVec v) (realVec t)) (hq : ∀ j, 0 ≤ (q j:ℝ))
    (cq : dot (realVec q) (realVec v) ≤ 1) :
    let x := compute vs js A v t q
    ∃ ext d, (∀ s : ℚ, ext (s:ℝ) = realVec (deltaOut x s)) ∧
      LP A (realVec v) (realVec t) (realVec q) ext (fun j => realVec (yOut A x j)) d := by
  obtain ⟨z,hz,h⟩ := witness g w hq cq
  have base := (facets_iff hv hj).mpr h
  simp only [add_zero] at base
  have hl : 0 < precision V := by unfold precision; positivity
  obtain ⟨bounds,ans⟩ := Descent.find_point _ hl (K_ge V t) hz (facets_bound w hq cq) base
  refine repaired w bounds ((facets_iff hv hj).mp ?_)
  intro r hr
  have a := Rat.cast_le (K:=ℝ) |>.mpr (ans r hr)
  push_cast at a
  simpa only [Descent.value,Descent.test,realVec,Rat.cast_sum,Rat.cast_mul] using! a

def oracle (vs : List V) (js : List I) (A : I → Finset V) (v t : I → ℚ)
    (k : ℚ) (p q : I → ℚ) : Finset V :=
  let x := compute vs js A v t q
  separate vs js A v t p q k (deltaOut x) (yOut A x)

theorem oracle_spec (hv : ∀ i, i ∈ vs) (hj : ∀ j, j ∈ js) (g : Good A (realVec v))
    (w : Scales (realVec v) (realVec t)) (hk : (0:ℝ) < k)
    (n : (Fintype.card V:ℝ) ≤ (k:ℝ)^3) :
    Project.Separates A v k (oracle vs js A v t k) := by
  intro p q hp hq cp cq
  obtain ⟨ext,d,he,hl⟩ := compute_lp hv hj g w hq cq
  exact separate_spec hv hj he w hl hp hq hk n cp cq

end Cube.Fit.Norm
namespace Cube.Fit.Bounded
open Learner
variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I]
def solveBlock [DecidableEq I] (vs : List V) (js : List I)
    (A : I → Finset V) (y : I → ℕ) (N : ℕ) :=
  let t := fun j => roundedScale N (y j)
  Project.atoms A (rationals y) (factor V)
    (Norm.oracle vs js A (rationals y) t (factor V))

theorem block_spec [DecidableEq I] [Nonempty I]
    {vs : List V} {js : List I} (hv : ∀ i, i ∈ vs)
    (hj : ∀ j, j ∈ js) (hn : 0 < Fintype.card V)
    {A : I → Finset V} {y : I → ℕ} {N : ℕ}
    (g : Good A (fun i => (y i:ℝ)/1000)) (hp : ∀ i, 0 < y i)
    (hy : ∀ i, y i ≤ 2^N) :
    let out := solveBlock vs js A y N
    let w := fun E => (Project.compact out E:ℝ)
    (∀ E, 0 ≤ w E) ∧ (∀ E, w E ≠ 0 → E ⊆ univ.biUnion A) ∧
      (∀ i, (y i:ℝ)/1000 ≤ coverage w (A i) ∧
        coverage w (A i) ≤ 79*kappa V*((y i:ℝ)/1000)) := by
  obtain ⟨hk,n⟩ := factor_ok hn
  let t := fun i => roundedScale N (y i)
  have et : realVec (rationals y) = fun i => (y i:ℝ)/1000 := by
    funext i; simp [realVec,rationals]
  have w : Scales (realVec (rationals y)) (realVec t) := by
    rw [et]; exact rounded_scales y hp hy
  let sep := Norm.oracle vs js A (rationals y) t (factor V)
  have sd : Project.Separates A (rationals y) (factor V) sep := by
    rw [← et] at g
    exact Norm.oracle_spec hv hj g w
      (by exact_mod_cast (show 0 < factor V by linarith)) n
  have pos (i) : 0 < rationals y i := by unfold rationals;have := hp i;positivity
  obtain ⟨_,mem,nn,fit⟩ := Project.recover pos hk sd
  refine ⟨fun E => Rat.cast_nonneg.mpr (nn E),?_,?_⟩
  · intro E ne
    by_contra hn'
    apply ne
    change (Project.compact (Project.atoms A (rationals y) (factor V) sep) E : ℝ) = 0
    suffices Project.compact (Project.atoms A (rationals y) (factor V) sep) E = 0 by simp [this]
    unfold Project.compact
    apply List.sum_eq_zero
    intro r hr
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
    rw [ite_eq_right (show a.1 ≠ E by rintro rfl;exact hn' (mem a ha).1)]
  · intro i
    simpa only [factor_cast,rationals,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] using! fit i


noncomputable section
variable {m : ℕ}

def weights (vs : List V) (A : Fin m → Finset V) (v L : Fin m → ℝ)
    (y : Fin m → ℕ) (N : ℕ) (z : ℝ) (E : Finset V) : ℝ :=
  Project.compact
    (solveBlock vs (ordered ↥(block v L z)) (dataRows A v L z)
      (fun i => y i.val) N) E

def train (vs : List V) (a : Sample V m) : Output V m :=
  let A := fun j => (a j).1
  let v := fun j => (a j).2
  let N := Round.count v
  let L := Round.key v (List.finRange m) N
  let y := Round.code v (List.finRange m) N
  ⟨N,L,y,weights vs A v L y (Round.bits N)⟩

variable {vs : List V} {f : Finset V → ℝ}
theorem valid (_nv : vs.Nodup) (hv : ∀ i, i ∈ vs)
    (hn : 0 < Fintype.card V) (hf : Target f) (A : Fin m → Finset V) :
    (train vs (observations f A)).valid (observations f A) := by
  let v := fun i => f (A i)
  let r := List.finRange m
  let N := Round.count v
  let L := Round.key v r N
  let y := Round.code v r N
  let W := weights vs A v L y (Round.bits N)
  have g : Groups v L y N := make_groups v r List.mem_finRange _ le_rfl
  refine ⟨g,?_⟩
  change BlockFits A v L y (kappa V) W
  have aux (z) (hz : z ∈ keys v L) :
      (∀ E, 0 ≤ W z E) ∧ (∀ E, W z E ≠ 0 → E ⊆ base A v L z) ∧
      ∀ i : ↥(block v L z), dataLabels v L y z i ≤ coverage (W z) (dataRows A v L z i) ∧
        coverage (W z) (dataRows A v L z i) ≤ 79*kappa V*dataLabels v L y z i := by
    have : Nonempty ↥(block v L z) := by
      obtain ⟨i,hi⟩ := Groups.block_nonempty hz
      exact ⟨⟨i,hi⟩⟩
    have hy (i : ↥(block v L z)) : 0 < y i.val := by
      have h := g.data_pos i
      unfold dataLabels at h
      exact_mod_cast (show (0:ℝ) < y i.val by linarith)
    have hx (i : ↥(block v L z)) : y i.val ≤ 2^Round.bits N :=
      (Round.ceiling_spec v r (show Round.count v ≤ N from le_rfl) i.val
        (mem_block.mp i.property).1).2.2
    rw [base_eq]
    exact block_spec hv (ord_in _) hn
      (A:=dataRows A v L z) (y:=fun i => y i.val)
      (g.good hf (fun _ => rfl) hz) hy hx
  exact ⟨fun z hz => (aux z hz).1,fun z hz => (aux z hz).2.1,
    fun z hz i hi => (aux z hz).2.2 ⟨i,hi⟩⟩

theorem empirical (nv : vs.Nodup) (hv : ∀ i, i ∈ vs)
    (hn : 0 < Fintype.card V) (hf : Target f) (A : Fin m → Finset V) :
    Stat.fits f (kappa V) A ((train vs (observations f A)).combine (observations f A)) :=
  Output.fit (valid nv hv hn hf A) hf hn

theorem generalizes {a : ℕ} {ε η : ℝ} (nv : vs.Nodup) (hv : ∀ i, i ∈ vs)
    (hn : 0 < Fintype.card V) (hf : Target f) (μ : Law (Finset V))
    (ep : 0 < ε) (e1 : ε < 1) (up : 0 < η) (u1 : η < 1)
    (ha : rounds ε a) (hm : samples (Fintype.card V) ε η a ≤ m) :
    ((μ.iid m).mean fun A => bit (ε < μ.mass (outside f
      (predict ((train vs (observations f A)).combine (observations f A)) (kappa V))
      (kappa V)))) ≤ η :=
  pmac_of_blocks (train vs) (fun _ h => valid nv hv hn h) hf hn μ ep e1 up u1 ha hm

end
end Cube.Fit.Bounded

