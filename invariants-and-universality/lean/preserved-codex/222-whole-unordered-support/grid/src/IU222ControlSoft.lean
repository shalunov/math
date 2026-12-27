import IU222ControlCut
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

theorem actual_soft (c₀ : 0 < c) (v : volume a * num c ≤ num h * num h) (e : 0 ≤ R)
    (t : num h * num h * R ≤ num n * num n * (4 * num c * H)) :
    volume a * R ≤ cap n H := by
  have w := mul_le_mul_of_nonneg_right v e
  apply cancel_le (show 0 < num c from nltZ.mpr c₀)
  unfold cap
  grind

theorem soft_at (o : Obstruction x n G C E) (y : Chart k f) (t : Indices M T) (w : 0 < h)
    (c₀ : 0 < c) (q : volume a * num c ≤ num h * num h) (e : Symmetry x (Y₀ i))
    (p : BoundAt k f G E n T b d u a Y₀ i c)
    (g : Thin (Lagging k f G E n T b d u Y₀ c m i j) (S (S a)))
    (l : j ≤ z) (v : 0 < z) :
    let B := composite k f G E n T b d u m h z
    let H := levelNorm m (weighted h z) z m
    Thin (fun r => ¬ volume a * delta m B r (Y₀ i r) ≤ cap n H) (S a) := by
  intro B H
  apply (Thin.either p g).sub
  intro r b₀
  by_cases a₀ : steady k f G E n T b d u r (Y₀ i r) c
  · refine .inr ⟨a₀,fun j₀ => b₀ ?_⟩
    have h₀ := e.edge a₀.1 a₀.2.1
    exact actual_soft c₀ q (delta_pos (compositeD y G E n t b d u m h z) m r (Y₀ i r))
      (actual_near o h₀ y t o.positive w v (j₀ _ l))
  exact .inl a₀

theorem soft_family (ad : AD M) (o : Obstruction x n G C E) (y : Chart k f) (t : Indices M T)
    (w : 0 < h) (c₀ : 0 < c) (q : volume a * num c ≤ num h * num h) (m : N M) (v : Actions M Y₀)
    (e : ∀ i, Symmetry x (Y₀ i)) (p : ∀ i, i < l → BoundAt k f G E n T b d u a Y₀ i c) :
    ∃ j, ∀ z, j ≤ z → 0 < z →
      Soft m a (cap n (levelNorm m (weighted h z) z m))
        (composite k f G E n T b d u m h z) l Y₀ := by
  obtain ⟨j,g⟩ := grid_family ad y G E n t b d u v c m l a
  exact ⟨j,fun _ l v i b => soft_at o y t w c₀ q (e i) (p i b) (g i b) l v⟩

end Switch
end IU222FO.Decode
