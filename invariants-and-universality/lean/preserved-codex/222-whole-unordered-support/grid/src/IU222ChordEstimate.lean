import IU222Circle
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


namespace Switch
set_option maxHeartbeats 8000000
variable {T L : N M → Real M → N M} {f g : Fn M} {k n b d i j p q a : N M}
    {G : M.obj} {x C E r s u v w : Real M} {P Q : Real M → Prop}
    {Y F : Real M → Real M}


open IU863.Labels.Walsh Lean.Grind.OrderedRing
set_option maxHeartbeats 12000000
variable {m c h : N M} {A₀ B₀ : Real M → Z M}


def δ (a b : N M) := (num a - num b) * (num a - num b)

theorem δ_pos (a b : N M) : 0 ≤ δ a b := IU863.Labels.Walsh.square _

theorem chord_unit (u : N M) (h : a ≤ n) : chord u n a a = radius u n * radius u n := by
  have := chord_identity u h h
  grind

theorem chord_le (u : N M) (h : a ≤ n) (l : b ≤ n) :
    chord u n a b ≤ radius u n * radius u n := by
  have e := chord_identity u h l
  have f : 0 ≤ factor u n a * factor u n b := mul_nonneg (nn _) (nn _)
  have := mul_nonneg (mul_nonneg (mul_nonneg (show (0:Z M) ≤ 2 by grind) f)
    (IU863.Labels.Walsh.square (num u))) (IU863.Labels.Walsh.square (num a - num b))
  grind

theorem radius_bounds (h : a ≤ n) (l : b ≤ n) (v : n ≤ k) :
    let U := num k * num k
    let W := factor k n a * factor k n b
    W * (U*U) ≤ radius k n * radius k n ∧ radius k n * radius k n ≤ 4 * W * (U*U) := by
  intro U W
  let A := num a * num a
  let B := num b * num b
  have x : 0 ≤ U := IU863.Labels.Walsh.square _
  have y : 0 ≤ A := IU863.Labels.Walsh.square _
  have z : 0 ≤ B := IU863.Labels.Walsh.square _
  have f : 0 ≤ W := mul_nonneg (nn _) (nn _)
  have L : A ≤ U := sq_mono (ll h v)
  have J : B ≤ U := sq_mono (ll l v)
  have p := mul_le_mul_of_nonneg_left
    (prod_bound x (show U ≤ U+A by grind) (show U ≤ U+B by grind)) f
  have q := mul_le_mul_of_nonneg_left (show U+A ≤ 2*U by grind) (show 0 ≤ U+B by grind)
  have r := mul_le_mul_of_nonneg_left (show U+B ≤ 2*U by grind) (show 0 ≤ 2*U by grind)
  have s := mul_le_mul_of_nonneg_left (show (U+A)*(U+B) ≤ 4*(U*U) by grind) f
  have g : radius k n * radius k n = W * ((U+A)*(U+B)) := by
    rw [congr (congrArg (fun r s : Z M => r*s) (radius_eq k h)) (radius_eq k l)]
    unfold W U A B
    grind
  grind

theorem chord_estimate (h : a ≤ n) (l : b ≤ n) (v : n ≤ k) :
    let U := num k * num k
    let R := radius k n * radius k n
    let D := R - chord k n a b
    U * D ≤ 2 * δ a b * R ∧ δ a b * R ≤ 2 * U * D := by
  obtain ⟨p,q⟩ := radius_bounds h l v
  have x := mul_le_mul_of_nonneg_left p (δ_pos a b)
  have y := mul_le_mul_of_nonneg_left q (δ_pos a b)
  dsimp only
  rw [chord_identity k h l]
  unfold δ at *
  grind

end Switch
end IU222FO.Decode
