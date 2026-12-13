module

public import Minkowski50.PackRanks
public import Minkowski50.Torus

@[expose] public section

open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Inhomogeneous.Frame
open scoped Classical
variable {n r s t : ℕ}
variable {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
variable [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
set_option linter.unusedSectionVars false

open Real

variable {A : Mat n}

lemma blockerRank (hn : 0 < n) (ha : |A.det| = 1)
    (s : Finset (Mark A)) (hx : ∃ x, ∀ i ∈ s, x ∈ cut i)
    (S : Finset (Euc n)) (hc : S.card < s.card) :
    ∃ p, p ∉ Submodule.span ℝ (S : Set (Euc n)) ∧
      Flags.Tight {y | ∀ i ∈ s, y ∈ cut i} p := by
  obtain ⟨x,hx⟩ := hx
  have hd : A.det ≠ 0 := by intro h; simp [h] at ha
  let W := Submodule.span ℝ (S : Set (Euc n))
  by_contra ht
  have hw : ∀ v ∈ s, ∀ h, okMinor v h → normal (rows h) ∈ W := by
    intro v hv h hh
    by_contra he
    exact ht ⟨normal (rows h),he,-loss v h,fun y hy => by
      rw [neg_neg]; exact normal_lb hh y (hy v hv)⟩
  have hall : ∀ v ∈ s, ∃ h, okMinor v h ∧ rows h ⊆ Finset.univ := by
    intro v _
    obtain ⟨h,hh⟩ := (((full_sq _).mpr hd).mul (rep v).full).has_minor
    exact ⟨h,hh,Finset.subset_univ _⟩
  obtain ⟨G,_,_,hG⟩ := ranks_below hn ha x s hx W hw Finset.univ hall
  have hW : Module.finrank ℝ W ≤ S.card := finrank_span_finset_le_card S
  exact hc.not_ge ((hG.trans (Submodule.finrank_mono inf_le_left)).trans hW)

lemma blockerWidth (hn : 0 < n) (ha : |A.det| = 1)
    (s : Finset (Mark A)) (hx : ∃ x, ∀ i ∈ s, x ∈ cut i) : s.card ≤ n := by
  obtain ⟨x,hx⟩ := hx
  have hd : A.det ≠ 0 := by intro h; simp [h] at ha
  refine le_trans ?_ (Finset.card_range n).le
  apply Finset.card_le_card_of_injOn (fun v : Mark A => (rep v).k)
  · exact fun v hv => Finset.mem_range.mpr (rank_flag hn ha (hx v hv)).2
  · exact fun v hv w hw he => (cmp_flag hn hd (hx w hw) (hx v hv) he.le).2 he

/-- Every normalized real lattice has an actual positive diagonal translate that is stable.
This uses the Harder–Narasimhan flag and the preceding finite-normal Brouwer argument. -/
theorem stable_translate (hn : 0 < n) (ha : |A.det| = 1) :
    ∃ d : Vec n, (∀ i, 0 < d i) ∧ (∏ i, d i) = 1 ∧ Stable (diagonal d*A) := by
  have hd : A.det ≠ 0 := by intro h; simp [h] at ha
  let B : Flags.Blocker (Mark A) (Euc n) n :=
    ⟨cut,cut_open hn hd,normals n,near_normals hd,blockerRank hn ha,blockerWidth hn ha⟩
  obtain ⟨x,hx⟩ := Flags.gap B
  exact ⟨scale x,fun i => exp_pos _,dil_prod hn x,stable_of_no_cut hn ha x hx⟩

theorem orbit (hn : 0 < n) : OrbitStability n := by
  intro A ha
  obtain ⟨d,hpos,hprod,hst⟩ := stable_translate hn ha
  refine ⟨diagonal d*A,fun _ => d,fun _ => 1,hst,fun _ =>
    ⟨hpos,hprod,Z.one,by simp⟩,?_⟩
  intro i j
  simp only [Matrix.mul_one]
  exact tendsto_const_nhds

end Inhomogeneous.Frame
end
