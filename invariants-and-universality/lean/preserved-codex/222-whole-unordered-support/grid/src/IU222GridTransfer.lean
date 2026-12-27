import IU222GridImage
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


open Directions
variable {B D : N M → Real M → Z M} {H R : Z M} {z : N M}
local notation "Σₜ" => IU863.Labels.Walsh.total


variable {B₀₀ : Real M → Real M → Z M} {l : N M}


variable {Y₀ : N M → Real M → Real M}

def Soft (m k : N M) (R : Z M) (B : Real M → Real M → Z M)
    (n : N M) (Y : N M → Real M → Real M) :=
  ∀ i, i < n → Thin (fun r => ¬volume k * delta m B r (Y i r) ≤ R) (S k)

def Broad (m : N M) (R : Z M) (B : Real M → Real M → Z M) :=
  Thin (fun s => ¬Thin (fun r => ¬ R ≤ 4 * delta m B r s) (S 1)) (S 1)

theorem pass_quiet (w : Approx B₀₀ F (S (S k))) (e : Soft m k R B₀₀ n Y₀)
    (v : ∀ i, Symmetry x (Y₀ i)) :
    Quiet m k R (fun r => B₀₀ (F r)) n Y₀ := by
  intro i l
  have u := v i
  have a := cofinal_thin (g:=Y₀ i) (fun j => ⟨j,refl _,u.levels j⟩) u.coded
    (show Thin (fun r => B₀₀ r ≠ B₀₀ (F r)) (S (S k)) from w)
  apply ((e i l).either (Thin.either w a)).sub
  intro r g
  by_cases q : B₀₀ r = B₀₀ (F r)
  · by_cases b : B₀₀ (Y₀ i r) = B₀₀ (F (Y₀ i r))
    · apply Or.inl
      unfold delta
      rw [q,b]; exact g
    exact .inr (.inr b)
  exact .inr (.inl q)

theorem pass_broad (w : Approx B₀₀ F (S 1)) (e : Broad m R B₀₀) :
    Thin (fun s => ¬Thin (fun r => ¬ R ≤ 4 * delta m (fun r => B₀₀ (F r)) r s) 1) 1 := by
  apply (Thin.either e w).sub
  intro s g
  by_cases q : B₀₀ s = B₀₀ (F s)
  · apply Or.inl
    intro a
    apply g
    apply (Thin.either a w).sub
    intro r u
    by_cases b : B₀₀ r = B₀₀ (F r)
    · apply Or.inl
      unfold delta
      rw [q,b]; exact u
    exact .inr b
  exact .inr q

theorem pressure_impossible (v : ZRR B₀₀) (f : Grid l B₀₀) (e : baseDelay d ≤ l)
    (h : 0 < H) (p : 0 ≤ R) (u : ∀ r s, delta m B₀₀ r s ≤ R)
    (q : ∀ i, i = 0 ∨ i = 1 → Quiet m k R B₀₀ (eight M) (bank d i))
    (w : Quiet m k R B₀₀ (baseDelay d) toggleBit)
    (t : Thin (fun s => ¬Thin (fun r => ¬ H ≤ 4 * delta m B₀₀ r s) 1) 1)
    (y : 32 * weightCount d * R < volume k * H) : False := by
  have a := width_upper v f e p u q w
  have b := mul_le_mul_of_nonneg_left (wide_mean v f (show 0 ≤ H by grind) t)
    (show 0 ≤ volume k by have := vol_pos k; grind)
  have g := mul_lt_mul_of_pos_left y (mul_pos (vol_pos l) (vol_pos l))
  grind

end Switch
end IU222FO.Decode
