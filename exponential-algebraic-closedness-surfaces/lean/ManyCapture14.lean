module
public import ManyClock14
public import HorizontalCapture14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.ManyCapture14
open Geo SurfaceSigns Capture14
variable {p r B : ℕ}

/-- The last coordinate of the marked curve is the sampled function's
height; all previous coordinates are the actual moving witness. -/
def trace (D : Sheet r B (p+2)) (s : ℝ) : Space (p+1) := fun i => D.val i.castSucc 0 s
def speed (D : Sheet r B (p+2)) (s : ℝ) : Space (p+1) := fun i => D.val i.castSucc 1 s
def mark (D : Sheet r B (p+2)) (s : ℝ) := D.val (Fin.last (p+1)) 0 s

theorem chain (D : Sheet r B (p+2)) (hr : 0 < r) (f : Space (p+1) → ℝ) {s : ℝ} (hs : unit s)
    (hd : DifferentiableAt ℝ f (trace D s)) (he : ∀ a, unit a → f (trace D a) = mark D a) :
    (∑ j, speed D s j * delta j f (trace D s)) = D.val (Fin.last (p+1)) 1 s := by
  have hs' : s ∈ Ioo (0:ℝ) 2 := ⟨hs.1,hs.2.trans (by norm_num)⟩
  have der (j : Fin (p+2)) := (D.2 j).diff 0 hr s hs'
  have ht : HasDerivAt (trace D) (speed D s) s := hasDerivAt_pi.mpr (fun j => der j.castSucc)
  have eq : mark D =ᶠ[𝓝 s] f ∘ trace D := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with a ha; exact (he a ha).symm
  have H := ((hd.hasFDerivAt.comp_hasDerivAt s ht).congr_of_eventuallyEq eq).unique (der (Fin.last (p+1)))
  rw [Slope14.linear_expand] at H
  simpa only [delta_eq_part hd,SurfaceSigns.part] using H

/-- A single speed factor times the horizontal derivative at a true
near-maximizer is bounded with cost linear in the number of transverse
coordinates. No individual derivative of the height in the distinguished
coordinate is bounded a priori. -/
theorem peak (D : Sheet r B (p+2)) (hr : 0 < r) (f : Space (p+1) → ℝ) {s M : ℝ} (hs : unit s)
    (hd : DifferentiableAt ℝ f (trace D s)) (he : ∀ a, unit a → f (trace D a) = mark D a)
    (ht : ∀ j : Fin p, |delta j.succ f (trace D s)| ≤ M) :
    |speed D s 0 * delta 0 f (trace D s)| ≤ B*(1+p*M) := by
  have H := chain D hr f hs hd he
  rw [Fin.sum_univ_succ] at H
  have hs' : s ∈ Ioo (0:ℝ) 2 := ⟨hs.1,hs.2.trans (by norm_num)⟩
  have hsum : |∑ j : Fin p, speed D s j.succ*delta j.succ f (trace D s)| ≤ (p:ℝ)*(B*M) := by
    apply (Finset.abs_sum_le_sum_abs ..).trans
    calc
     _ ≤ ∑ _ : Fin p, (B:ℝ)*M := by
       apply Finset.sum_le_sum; intro j _
       rw [abs_mul]
       exact mul_le_mul ((D.2 j.succ.castSucc).slope s hs') (ht j) (abs_nonneg _) (by positivity)
     _ = _ := by simp
  rw [show speed D s 0 * delta 0 f (trace D s) = D.val (Fin.last (p+1)) 1 s -
    ∑ j : Fin p, speed D s j.succ*delta j.succ f (trace D s) by linarith only [H]]
  refine (abs_sub ..).trans ?_
  linarith [((D.2 (Fin.last (p+1))).slope s hs')]

/-- Near-maximizer condition in terms of squared absolute value. The mark
captures the horizontal derivative everywhere on the entire transverse
cube. Degenerate speeds and zero-width fibres need no exception. -/
theorem transfer (D : Sheet r B (p+2)) (hr : 0 < r) (f : Space (p+1) → ℝ) {s M : ℝ} (hs : unit s)
    (hd : DifferentiableAt ℝ f (trace D s)) (he : ∀ a, unit a → f (trace D a) = mark D a)
    (ht : ∀ j : Fin p, |delta j.succ f (trace D s)| ≤ M)
    {g : ℝ} (hg : g^2 ≤ 1 + (delta 0 f (trace D s))^2) :
    |speed D s 0 * g| ≤ B*(2+p*M) := by
  have H := peak D hr f hs hd he ht
  let v := delta 0 f (trace D s)
  have hl : |g| ≤ 1+|v| := by
    dsimp [v]; nlinarith [sq_abs g,sq_abs (delta 0 f (trace D s)),abs_nonneg (delta 0 f (trace D s))]
  have hm := mul_le_mul_of_nonneg_left hl (abs_nonneg (speed D s 0))
  have hs' : s ∈ Ioo (0:ℝ) 2 := ⟨hs.1,hs.2.trans (by norm_num)⟩
  have hv : |speed D s 0| ≤ B := (D.2 (0 : Fin (p+1)).castSucc).slope s hs'
  rw [abs_mul] at H ⊢
  dsimp [v] at hm
  linarith only [hm,H,hv]

end EAC.ResultI.Count.HP.Uniform.ManyCapture14
