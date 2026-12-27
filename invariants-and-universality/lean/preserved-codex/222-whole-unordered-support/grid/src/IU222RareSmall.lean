import IU222RareMean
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


theorem small_mean (t : ZR A₀) (v : Flat m A₀) (h : 0 ≤ R)
    (p : ∀ r, A₀ r ≤ R) (e : Thin (fun r => ¬ volume k * A₀ r ≤ R) k) :
    volume k * mass m A₀ ≤ 2 * volume m * R := by
  let L := fun r => ¬ volume k * A₀ r ≤ R
  have a : Region M L := fun r => (((ZV.const _).mul (t r)).le (ZV.const _)).neg
  have b : Local m L := fun r s d => by unfold L; rw [v r s d]; exact fun j => j
  have q := mul_le_mul_of_nonneg_left (rare a b e) h
  have z := massLe m ((zrC (volume k)).mul t)
    ((zrC R).add ((zrC (volume k*R)).mul (weightR a))) (by
    intro r
    by_cases l : L r
    · rw [weight,one_yes l]
      have := mul_le_mul_of_nonneg_left (p r) (show 0 ≤ volume k by have := vol_pos k; grind)
      grind
    rw [weight,one_no l]; unfold L at l; grind)
  rw [massMul _ t,massAdd _ (zrC _) ((zrC _).mul (weightR a)),massC,massMul _ (weightR a)] at z
  grind

def Grid (l : N M) (B : Real M → Real M → Z M) :=
  ∀ r s, Agree r s l → B r = B s

theorem deltaD (m : N M) (v : ZRR B₀₀) : ZRR (delta m B₀₀) := by
  intro Γ A r s a b
  let t := sampleD m (Num.norm (V.last A))
  have u := (v a.up t).sub (v b.up t)
  exact massD (F:=fun x p => (B₀₀ (r x) p - B₀₀ (s x) p) * (B₀₀ (r x) p - B₀₀ (s x) p))
    m (u.mul u)

theorem delta_pos (v : ZRR B₀₀) (m : N M) (r s : Real M) : 0 ≤ delta m B₀₀ r s :=
  positive_energy m (F:=fun p => B₀₀ r p - B₀₀ s p)
    (fun _ _ _ p => (v (RV.const r) p).sub (v (RV.const s) p))

def width (l m : N M) (B : Real M → Real M → Z M) :=
  mass l (fun s => mass l (fun r => delta m B r s))

theorem wide_mean (v : ZRR B₀₀) (f : Grid l B₀₀) (h : 0 ≤ R)
    (e : Thin (fun s => ¬Thin (fun r => ¬ R ≤ 4 * delta m B₀₀ r s) 1) 1) :
    volume l * (volume l * R) ≤ 16 * width l m B₀₀ := by
  have u := vol_pos l
  let J := fun s => mass l (fun r => delta m B₀₀ r s)
  have a : ZR J := fun _ A _ s => massD (F:=fun t r => delta m B₀₀ r _) l
    (deltaD m v (sampleD l (Num.norm (V.last A))) s.up)
  have b : Flat l J := fun r s e => by unfold J delta; rw [f r s e]
  have c (s : Real M) : ZR (fun r => delta m B₀₀ r s) :=
    fun _ _ _ r => deltaD m v r (RV.const _)
  have d (s : Real M) : Flat l (fun r => delta m B₀₀ r s) :=
    fun r t e => by dsimp only [delta]; rw [f r t e]
  have g (s : Real M) : 0 ≤ J s := by
    have x := massLe l (zrC 0) (c s) (fun r => delta_pos v _ _ _)
    rw [massC] at x
    unfold J
    grind
  have z := large_mean (H:=8) a b (mul_nonneg (show 0 ≤ volume l by grind) h) g
    (e.sub (fun s p u => p (by
      have t := large_mean (c s) (d s) h (fun _ => delta_pos v _ _ _) u (by grind)
      unfold J; grind))) (by grind)
  change volume l * (volume l * R) ≤ 16 * mass l J
  grind

end Switch
end IU222FO.Decode
