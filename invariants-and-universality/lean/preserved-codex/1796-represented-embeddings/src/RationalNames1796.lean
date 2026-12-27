import LabelCalculus1796

/-! Choose the first rational in a fixed enumeration meeting a shrinking
cut test. All its coordinates are read from one owned table. -/
noncomputable section
namespace IU1796
open Filter Topology IU1794.Extension
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}

def width (n : ℕ) : ℚ := 1 / (n + 1 : ℚ)
def close (x : ℝ) (n : ℕ) (r : ℚ) := (r : ℝ) < x ∧ x ≤ ((r + width n : ℚ) : ℝ)

theorem pick (x : ℝ) (n : ℕ) :
    ∃ r : ℚ, close x n r ∧ ∀ s, close x n s → Encodable.encode r ≤ Encodable.encode s := by
  classical
  have h : (0 : ℝ) < (width n : ℝ) := by unfold width; positivity
  obtain ⟨r,lo,hi⟩ := exists_rat_btwn (sub_lt_self x h)
  have e : ∃ i : ℕ, ∃ q : ℚ, close x n q ∧ Encodable.encode q = i := by
    refine ⟨_,r,⟨hi,?_⟩,rfl⟩
    rw [Rat.cast_add]
    linarith
  obtain ⟨q,t,k⟩ := Nat.find_spec e
  exact ⟨q,t,fun s hs => k.le.trans (Nat.find_min' e ⟨s,hs,rfl⟩)⟩

def testRat (a : Table B) (n : ℕ) (q : ℚ) := a n q ⊓ (a n (q + width n))ᶜ

def approx (a : Table B) : ℕ → ℚ → B :=
  fun n q => testRat a n q ⊓ ⨅ r, testRat a n r ⇨ Ground (Encodable.encode q ≤ Encodable.encode r) B

def Approximates (G : Generic M B) : Prop :=
  ∀ x : ℝ, RealIn G x → ∃ s : ℕ → ℚ, Rationals G s ∧ Tendsto (fun n => (s n : ℝ)) atTop (𝓝 x)

theorem approximates : ∀ᶠ M in club, ∀ G : Generic M B, Approximates G := by
  have tr (a : Table B) (n : ℕ) (q : ℚ) :=
    (Truth.atom (a n q)).and (Truth.atom (a n (q + width n))).neg
  have t (a : Table B) (n : ℕ) (q : ℚ) :=
    (tr a n q).and (allCount fun r => (tr a n r).imp
      (truth_ground (Encodable.encode q ≤ Encodable.encode r)))
  unfold Truth at t
  filter_upwards [diagonalS fun a : Table B => (has (approx a)).and
    (countably fun n => countably (t a n))] with M h G x hx
  obtain ⟨a,ha,e⟩ := hx
  choose s hs k using pick x
  refine ⟨s,⟨_,(h a ha).1,fun n q => ((h a ha).2 n q G).trans ?_⟩,?_⟩
  · unfold Reads at e
    simp only [e,not_lt]
    change (close x n q ∧ ∀ r, close x n r → Encodable.encode q ≤ Encodable.encode r) ↔ s n = q
    constructor
    · rintro ⟨hq,v⟩
      exact Encodable.encode_injective ((k n q hq).antisymm (v _ (hs n)))
    · rintro rfl
      exact ⟨hs n,k n⟩
  · have l : Tendsto (fun n => x - (width n : ℝ)) atTop (𝓝 x) := by
      simpa only [width,Rat.cast_div,Rat.cast_add,Rat.cast_one,Rat.cast_natCast,sub_zero] using
        (tendsto_const_nhds (x := x)).sub
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' l tendsto_const_nhds
      (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n => (hs n).1.le)
    have g := (hs n).2
    rw [Rat.cast_add] at g
    exact sub_le_iff_le_add.mpr g

end IU1796
