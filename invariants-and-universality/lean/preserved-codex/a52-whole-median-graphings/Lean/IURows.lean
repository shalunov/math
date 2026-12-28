import IUSumCodes
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
Pointwise probabilities and genuine ℓ¹ variation. We write rows on
the entire space by zero extension from the connectedness relation.
The input definition imposes no finite support or support-radius bound.
-/
noncomputable section
open scoped Classical
open SimpleGraph GH Finset MedianCore
namespace IUMedian
universe u
variable {X : Type u} {G : SimpleGraph X}
open Weiss MeasureTheory
open scoped ENat
variable [MeasurableSpace X]

open Filter
open scoped Topology
variable {R : ℕ} {ε : ℝ} {μ : X → X → ℝ}

def l1 (p q : X → ℝ) := ∑' z, |p z - q z|

structure Law (G : SimpleGraph X) (R : ℕ) (ε : ℝ) (μ : X → X → ℝ) : Prop where
  joint : Measurable (fun p : X × X => μ p.1 p.2)
  pos : ∀ x z, 0 ≤ μ x z
  supported : ∀ x z, ¬ G.Reachable x z → μ x z = 0
  prob : ∀ x, HasSum (μ x) 1
  close : ∀ x y, Near G R x y → l1 (μ x) (μ y) ≤ ε

def UAmenable (G : SimpleGraph X) :=
  ∀ R : ℕ, ∀ ε : ℝ, 0 < ε → ∃ μ, Law G R ε μ

def UniformRows (G : SimpleGraph X) :=
  ∀ R : ℕ, ∀ ε : ℝ, 0 < ε →
    ∃ (μ : X → X → ℝ) (T : ℕ), Law G R ε μ ∧ ∀ x z, ¬Near G T x z → μ x z = 0

theorem UniformRows.forget (u : UniformRows G) : UAmenable G := by
  intro r e t
  obtain ⟨m,_,a,_⟩ := u r e t
  exact ⟨m,a⟩

theorem Law.abs_sum (l : Law G R ε μ) (x y : X) :
    Summable (fun z => |μ x z - μ y z|) :=
  ((l.prob x).summable.sub (l.prob y).summable).abs

theorem Law.small (l : Law G R ε μ) (x y : X) (t : Near G R x y) (s : Finset X) :
    ∑ z ∈ s, |μ x z - μ y z| ≤ ε :=
  ((l.abs_sum x y).sum_le_tsum _ (fun _ _ => abs_nonneg _)).trans (l.close x y t)

theorem Law.atMost (l : Law G R ε μ) (x : X) (s : Finset X) :
    ∑ z ∈ s, μ x z ≤ 1 :=
  ((l.prob x).summable.sum_le_tsum _ (fun z _ => l.pos x z)).trans_eq (l.prob x).tsum_eq

def mass (s : Finset X) (p : X → ℝ) (A : Set X) := ∑ z ∈ s, if z ∈ A then p z else 0

/-- Finite rows in ambient coordinates. The container can vary with x.
This input for the wall argument is proved from Law below. -/
structure SimpleRows (G : SimpleGraph X) (R : ℕ) (ε : ℝ) where
  bag : X → Finset X
  wt : X → X → ℝ
  mb : BorelRel (fun x z => z ∈ bag x)
  mw : Measurable (fun z : X × X => wt z.1 z.2)
  reach : ∀ x z, z ∈ bag x → G.Reachable x z
  pos : ∀ x z, z ∈ bag x → 0 ≤ wt x z
  prob : ∀ x, ∑ z ∈ bag x, wt x z = 1
  near : ∀ x y, Near G R x y → ∀ A : Set X,
    |mass (bag x) (wt x) A - mass (bag y) (wt y) A| ≤ ε

omit [MeasurableSpace X] in
theorem mass_filter (s : Finset X) (p : X → ℝ) (A : Set X) :
    mass s p A = ∑ z ∈ s.filter (· ∈ A), p z := (sum_filter _ _).symm

theorem Law.big_ball (l : Law G R ε μ) (B : BG G) (x : X) {δ : ℝ} (hd : 0 < δ) :
    ∃ n : ℕ, 1 - δ < ∑ z ∈ B.ball n x, μ x z := by
  have t : Tendsto (fun s : Finset X => ∑ z ∈ s, μ x z) atTop (𝓝 1) := l.prob x
  obtain ⟨s,hs⟩ := (t.eventually (lt_mem_nhds (sub_lt_self (1:ℝ) hd))).exists
  let T := s.filter (G.Reachable x)
  have eq : ∑ z ∈ T, μ x z = ∑ z ∈ s, μ x z :=
    sum_subset (filter_subset _ _) fun z hz h => l.supported x z
      (fun a => h (mem_filter.mpr ⟨hz,a⟩))
  let n := T.sup (G.dist x)
  have sub : T ⊆ B.ball n x := by
    intro z hz
    apply B.ball_iff.mpr
    have e := (mem_filter.mp hz).2
    exact e.coe_dist_eq_edist.symm.le.trans (Nat.cast_le.mpr (le_sup (f:=G.dist x) hz))
  refine ⟨n,lt_of_lt_of_le ?_ (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => l.pos x _))⟩
  rwa [eq]

theorem Law.mass_le (l : Law G R ε μ) (x y : X) (h : Near G R x y)
    (s t : Finset X) (ht : 1 - ε ≤ ∑ z ∈ t, μ y z) (A : Set X) :
    mass s (μ x) A ≤ mass t (μ y) A + 2 * ε := by
  have m : mass s (μ x) A - mass s (μ y) A ≤ ε := by
    rw [mass_filter,mass_filter,← sum_sub_distrib]
    exact (sum_le_sum (fun _ _ => le_abs_self _)).trans (l.small _ _ h _)
  have disj (T : Set X) (hT : T = Aᶜ) : Disjoint (s.filter (· ∈ A)) (t.filter (· ∈ T)) := by
    apply Finset.disjoint_left.mpr
    intro i hs ht
    have e : i ∈ T := (mem_filter.mp ht).2
    rw [hT] at e
    exact e (mem_filter.mp hs).2
  have q : mass s (μ y) A + mass t (μ y) Aᶜ ≤ 1 := by
    rw [mass_filter,mass_filter,← sum_union (disj Aᶜ rfl)]
    exact l.atMost _ _
  have e : mass t (μ y) A + mass t (μ y) Aᶜ = ∑ z ∈ t, μ y z := by
    rw [mass,mass,← sum_add_distrib]
    apply sum_congr rfl
    intro z _
    by_cases b : z ∈ A <;> simp [b]
  linarith

def correction (s : Finset X) (x : X) (p : X → ℝ) (z : X) :=
  p z + if x = z then 1 - ∑ t ∈ s, p t else 0

omit [MeasurableSpace X] in
theorem corrected_mass {x : X} {s : Finset X} (hx : x ∈ s) (p : X → ℝ) (A : Set X) :
    mass s (correction s x p) A =
      mass s p A + if x ∈ A then 1 - ∑ t ∈ s, p t else 0 := by
  rw [mass_filter,mass_filter]
  unfold correction
  rw [sum_add_distrib]
  simp [hx]

variable [StandardBorelSpace X]

theorem truncate_rows (B : BG G) (l : Law G R (ε/4) μ) (he : 0 < ε) :
    Nonempty (SimpleRows G R ε) := by
  have hd : 0 < ε/4 := by positivity
  let p (n : ℕ) (x : X) := 1 - ε/4 < ∑ z ∈ B.ball n x, μ x z
  have m (n : ℕ) : Borel (p n) := by
    have mb : BorelRel (fun x z => z ∈ B.ball n x) :=
      (B.near n).congr fun _ => B.ball_iff.symm
    have s := B.sum measurable_id (B.ball n) μ
      (fun _ _ h => near_reach (B.ball_iff.mp h)) mb l.joint
    exact measurableSet_lt measurable_const s
  have ex (x) : ∃ n, p n x := l.big_ball B x hd
  let idx (x : X) := Nat.find (ex x)
  let bag (x : X) := B.ball (idx x) x
  have mb : BorelRel (fun x z => z ∈ bag x) := by
    have mi : Measurable idx := measurable_find ex m
    refine (borel_ex (fun n => Borel.and
      (borel_equal.pull (mi.comp measurable_fst) (measurable_const (a:=n))) (B.near n))).congr ?_
    intro z
    simp [bag,B.ball_iff]
  have big (x : X) : 1 - ε/4 ≤ ∑ z ∈ bag x, μ x z := le_of_lt (Nat.find_spec (ex x))
  have has (x : X) : x ∈ bag x := B.ball_iff.mpr (near_self _ _ _)
  have reach (x z : X) (hz : z ∈ bag x) : G.Reachable x z := near_reach (B.ball_iff.mp hz)
  let w (x : X) := correction (bag x) x (μ x)
  have side (x y : X) (h : Near G R x y) (A : Set X) :
      mass (bag x) (w x) A - mass (bag y) (w y) A ≤ ε := by
    have t := l.mass_le x y h (bag x) (bag y) (big y) A
    unfold w
    rw [corrected_mass (has x),corrected_mass (has y)]
    split_ifs <;> linarith [big x,l.atMost y (bag y)]
  refine ⟨⟨bag,w,mb,?_,reach,?_,?_,?_⟩⟩
  · have sm := B.sum measurable_id bag μ reach mb l.joint
    exact l.joint.add (Measurable.ite borel_equal
      (measurable_const.sub (sm.comp measurable_fst)) measurable_const)
  · intro x z _
    apply add_nonneg (l.pos _ _)
    split
    · exact sub_nonneg.mpr (l.atMost x _)
    · exact le_rfl
  · intro x
    unfold w correction
    rw [sum_add_distrib]
    simp [has]
  · intro x y h A
    exact abs_sub_le_iff.mpr ⟨side x y h A,side y x (near_symm h) A⟩

end IUMedian
