module

public import Minkowski50.Near
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Tactic.FunProp

@[expose] public section

open Filter Topology Finset
namespace Inhomogeneous
noncomputable section
variable {n : ℕ}

def VLim (x : ℕ → Vec n) (y : Vec n) : Prop := ∀ i, Tendsto (fun k => x k i) atTop (𝓝 (y i))
def MLim (A : ℕ → Mat n) (B : Mat n) : Prop :=
  ∀ i j, Tendsto (fun k => A k i j) atTop (𝓝 (B i j))

lemma MLim.tendsto {A : ℕ → Mat n} {B : Mat n} (h : MLim A B) : Tendsto A atTop (𝓝 B) := by
  exact (show Tendsto (fun k i j => A k i j) atTop (𝓝 (fun i j => B i j))
    from tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mpr (h i)))

lemma MLim.det {A : ℕ → Mat n} {B : Mat n} (h : MLim A B) :
    Tendsto (fun k => (A k).det) atTop (𝓝 B.det) :=
  (continuous_id.matrix_det (n := Fin n) (R := ℝ)).continuousAt.tendsto.comp h.tendsto

lemma center_limit {H : ℕ → Mat n} {c : ℕ → Vec n}
    (hh : MLim H 0) (hc : VLim c (fun _ => 1/2)) :
    ∀ i, Tendsto (fun k => (∑ j, |H k i j|) + |offset (H k) (c k) i|) atTop (𝓝 0) := by
  intro i
  have h0 : Tendsto (fun k => ∑ j, |H k i j|) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum univ (fun j _ => (hh i j).abs)
  have h1 : Tendsto (fun k => ∑ j, (1+H k) i j) atTop (𝓝 1) := by
    have hh' : ∀ j, Tendsto (fun k => (1+H k) i j) atTop (𝓝 ((1 : Mat n) i j)) := by
      intro j
      simpa using (tendsto_const_nhds (x := (1 : Mat n) i j)).add (hh i j)
    simpa [Matrix.one_apply] using tendsto_finsetSum univ (fun j _ => hh' j)
  have ht := h0.add (((hc i).const_mul 2).sub h1).abs
  norm_num [offset] at ht ⊢
  exact ht

/-- The witness persists even at the sharp cubic limit. -/
theorem eventual_hit {A : ℕ → Mat n} {c : ℕ → Vec n}
    (ha : MLim A 1) (hc : VLim c (fun _ => 1/2)) :
    ∀ᶠ k in atTop, Hit (A k) (c k) := by
  let d : ℕ → Vec n := fun k i => (A k i i)⁻¹
  let B := fun k => Matrix.diagonal (d k) * A k
  let H := fun k => B k - 1
  let y : ℕ → Vec n := fun k i => d k i * c k i
  have hdiag : ∀ i, Tendsto (fun k => A k i i) atTop (𝓝 1) := fun i => by simpa using ha i i
  have hd : ∀ i, Tendsto (fun k => d k i) atTop (𝓝 1) := fun i => by
    simpa [d] using (hdiag i).inv₀ one_ne_zero
  have hb : MLim B 1 := by
    intro i j
    simpa [B, Matrix.diagonal_mul] using (hd i).mul (ha i j)
  have hh : MLim H 0 := by
    intro i j
    simpa [H] using (hb i j).sub (tendsto_const_nhds (x := (1 : Mat n) i j))
  have hy : VLim y (fun _ => 1/2) := fun i => by
    simpa [y] using (hd i).mul (hc i)
  have ep : ∀ᶠ k in atTop, ∀ i, 0 < A k i i :=
    eventually_all.mpr (fun i => (hdiag i).eventually_const_lt zero_lt_one)
  have ed : ∀ᶠ k in atTop, 1/2 < (B k).det :=
    hb.det.eventually_const_lt (by simp; norm_num)
  have es : ∀ᶠ k in atTop, ∀ i j, 4 * permCount n * |H k i j| < 1 := by
    refine eventually_all.mpr (fun i => eventually_all.mpr (fun j => ?_))
    exact ((hh i j).abs.const_mul (4 * permCount n)).eventually_lt_const (by simp)
  have ec : ∀ᶠ k in atTop, ∀ i, (∑ j, |H k i j|) + |offset (H k) (y k) i| < 1 :=
    eventually_all.mpr (fun i => (center_limit hh hy i).eventually_lt_const zero_lt_one)
  filter_upwards [ep,ed,es,ec] with k hk he hs hct
  have hz : ∀ i, H k i i = 0 := by
    intro i
    simp [H,B,d,Matrix.diagonal_mul,(hk i).ne']
  have heq : 1 + H k = B k := by unfold H; abel
  have he' : 1/2 ≤ (1+H k).det := heq.symm ▸ he.le
  have hh' := local_center_hit (H k) (y k) hz he' (fun i j => (hs i j).le) hct
  rw [heq] at hh'
  exact row_rescale (A k) (c k) (d k) (fun i => inv_ne_zero (hk i).ne') hh'

end
end Inhomogeneous
