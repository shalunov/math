import IU881FeatureArc
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze.Block.Fourier
open IU862.Native.Arithmetic hiding add_assoc mul_add mul_zero mul_comm mul_assoc
open IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6200000
set_option maxRecDepth 6400
variable {G B μ ν E X Y Z F L R T U H : M.obj} {p x : Real M} {a n w k : N M} {Dset : M.obj}
         {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M} {f g : Γ → M.obj}
variable (d : HistoryData M) {b : N M}
variable {W P Q : Real M → M.obj}
open IU222FO.CertifiedRecoding
variable {l : N M} {c : N M} {m : Nat} {z : Real M}
open IU821FO (pow pow_pos stretch stretchD stretch_zero stretch_s)
local infixl:70 " *ₘ " => IU862.Native.Arithmetic.times
local infixl:65 " +ₘ " => plus
open IU821FO (Level extend InCyl Cyl cyl_eq own)
variable {β r s : Nat} {u v : N M}
open IU821FO (cylD)
open IU821FO (agreeCyl unword unword_cyl)
variable {objs : N M → M.obj} {meas : M.obj → M.obj}
variable {Φ : N M → Real M → M.obj}
variable {s₁ s₂ s₃ s₄ δ ε : SR M} {Ψ : N M → Real M → M.obj}
variable {J K L₁ L₂ : N M → SR M}
variable {r₁ r₂ : SR M}

def metric (n : N M) (J K : N M → SR M) := fold n (fun i => distSq (J i) (K i))
theorem SV.squared {s t : Γ → SR M} (h : SV A s) (g : SV A t) :
    SV A (fun a => distSq (s a) (t a)) := (h.sub g).mul (h.sub g)
theorem RC.squared (h : RC J) (g : RC K) : RC (fun i => distSq (J i) (K i)) :=
  (h.sub g).mul (h.sub g)
theorem metric_nonneg (h : RC J) (g : RC K) (n : N M) : 0 ≤ metric n J K :=
  fold_nonnegative (h.squared g) (fun _ _ => mul_self_nonneg _)

theorem metric_triangle (h : RC J) (g : RC K) (p : RC L₁) (n : N M) :
    metric n J K ≤ 2 * (metric n J L₁ + metric n K L₁) := by
  unfold metric
  rw [← fold_add (h.squared p) (g.squared p),← fold_scale ((h.squared p).add (g.squared p))]
  apply fold_mono (h.squared g) ((RC.const _).mul ((h.squared p).add (g.squared p)))
  intro i _
  have := mul_self_nonneg (J i + K i - 2*L₁ i)
  unfold distSq; grind only

theorem metric_expand (h : RC J) (g : RC K) (n : N M) :
    metric n J K + 2 * dot n J K = dot n J J + dot n K K := by
  unfold metric dot
  rw [← fold_scale (h.mul g),← fold_add (h.squared g) ((RC.const _).mul (h.mul g)),
    ← fold_add (h.mul h) (g.mul g)]
  apply fold_congr ((h.squared g).add ((RC.const _).mul (h.mul g))) ((h.mul h).add (g.mul g))
  intro i _; unfold distSq; grind only

theorem feature_normal (p : narrow δ) (h : boundedSeq J) (n : N M) :
    dot (pow n) (feature δ J n) (feature δ J n) = 1 := by
  rw [feature_dot h.1 h.1]
  unfold affinityProduct
  have c := h.1.aff h.1 δ
  apply D.ind (r:=fun i => product i (affinities δ J J) = 1)
    ((c.productV (Num.norm (V.root M))).eq (SV.const _)) (product_zero _) _ n
  intro i ih
  have u := (chord_value (narrow_mul p (h.2 i))).1
  rw [product_step c,ih,_root_.one_mul]
  change (δ * J i)*(δ * J i) + chord (δ*J i)*chord (δ*J i) = 1
  grind only

theorem feature_distance (p : narrow δ) (h : boundedSeq J) (g : boundedSeq K) (n : N M) :
    metric (pow n) (feature δ J n) (feature δ K n) = 2*(1-affinityProduct δ J K n) := by
  have w := metric_expand (h.1.feat δ n) (g.1.feat δ n) (pow n)
  rw [feature_normal p h,feature_normal p g,feature_dot h.1 g.1] at w
  grind only

theorem affinity_product_bound (p : narrow δ) (h : boundedSeq J) (g : boundedSeq K) (n : N M) :
    interval (affinityProduct δ J K n) :=
  product_bound ⟨h.1.aff g.1 δ,fun i => (aff_scaled p (h.2 i) (g.2 i)).1⟩ _

theorem product_metric (p : narrow δ) (h : boundedSeq J) (g : boundedSeq K) (n : N M) :
    affinityProduct δ J K n * (δ*δ*metric n J K) ≤ 2*(1-affinityProduct δ J K n) ∧
    1-affinityProduct δ J K n ≤ δ*δ*metric n J K := by
  let W := affinities δ J K
  have c := h.1.aff g.1 δ
  have v := h.1.squared g.1
  unfold affinityProduct metric
  apply D.ind (r:=fun i => product i W * (δ*δ*metric i J K) ≤ 2*(1-product i W) ∧
    1-product i W ≤ δ*δ*metric i J K) _ _ _ n
  · let i := Num.norm (V.root M)
    have a := c.productV i
    have b := (SV.const (δ*δ)).mul (v.folded i)
    have y := (SV.const 1).sub a
    exact ((a.mul b).le ((SV.const _).mul y)).and (y.le b)
  · unfold metric; rw [product_zero,fold_zero v]; grind only
  intro i ih
  have a : interval (product i W) := affinity_product_bound p h g i
  have f : interval (W i) ∧ δ*δ*distSq (J i) (K i) ≤ 2*(1-W i) ∧
      1-W i ≤ δ*δ*distSq (J i) (K i) := aff_scaled p (h.2 i) (g.2 i)
  have x := mul_le_mul_of_nonneg_left f.1.2 a.1
  have t := mul_le_mul_of_nonneg_right (show product i W * W i ≤ product i W by grind only)
    (mul_nonneg (mul_self_nonneg δ) (metric_nonneg h.1 g.1 i))
  have y := mul_le_mul_of_nonneg_right f.1.2 (mul_nonneg a.1
    (mul_nonneg (mul_self_nonneg δ) (show 0 ≤ distSq (J i) (K i) from mul_self_nonneg _)))
  have o := mul_le_mul_of_nonneg_left f.2.1 a.1
  have j := mul_nonneg (sub_nonneg.mpr a.2) (sub_nonneg.mpr f.1.2)
  rw [product_step c,show metric (S i) J K = metric i J K + distSq (J i) (K i) from fold_succ v i]
  grind only

theorem feature_forward (p : narrow δ) (h : boundedSeq J) (g : boundedSeq K) (n : N M) :
    metric (pow n) (feature δ J n) (feature δ K n) ≤ 2 ∧
    metric (pow n) (feature δ J n) (feature δ K n) ≤ 2*δ*δ*metric n J K := by
  rw [feature_distance p h g]
  have := (product_metric p h g n).2
  have := (affinity_product_bound p h g n).1
  grind only

theorem feature_inverse (p : narrow δ) (h : boundedSeq J) (g : boundedSeq K)
    (t : metric (pow n) (feature δ J n) (feature δ K n) ≤ 1) :
    δ*δ*metric n J K ≤ 2 := by
  rw [feature_distance p h g] at t
  have a := (product_metric p h g n).1
  have b := mul_le_mul_of_nonneg_right (show 1 ≤ 2*affinityProduct δ J K n by grind only)
    (mul_nonneg (mul_self_nonneg δ) (metric_nonneg h.1 g.1 n))
  grind only

theorem feature_monotone (p : narrow δ) (h : boundedSeq J) (g : boundedSeq K) (t : n ≤ k) :
    metric (pow n) (feature δ J n) (feature δ K n) ≤
      metric (pow k) (feature δ J k) (feature δ K k) := by
  rw [feature_distance p h g,feature_distance p h g]
  suffices affinityProduct δ J K k ≤ affinityProduct δ J K n by grind only
  have c := h.1.aff g.1 δ
  apply D.ind (r:=fun i => n ≤ i → product i (affinities δ J K) ≤ product n (affinities δ J K))
    _ _ _ k t
  · let i := Num.norm (V.root M)
    exact ((Num.const _).le i).imp ((c.productV i).le (SV.const _))
  · rintro (rfl|y)
    · exact le_rfl
    exact (lt0 _ y).elim
  intro i ih z
  rcases z with rfl|q
  · exact le_rfl
  have y : 0 ≤ product i (affinities δ J K) := (affinity_product_bound p h g i).1
  have r : affinities δ J K i ≤ 1 := (aff_scaled p (h.2 i) (g.2 i)).1.2
  rw [product_step c]
  exact (mul_le_mul_of_nonneg_left r y).trans (by rw [_root_.mul_one]; exact ih (ltS.mp q))
end IU881.Freeze.Block.Fourier
