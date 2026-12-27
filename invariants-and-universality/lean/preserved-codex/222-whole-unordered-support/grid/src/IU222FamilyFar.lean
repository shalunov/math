import IU222FamilyTest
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


theorem actual_far (y : Chart k f) (t : Indices M T) (w : 0 < h) (l : 0 < z)
    (p : i < n) (e : ∀ j, j < n → weighted (threshold n h) (Decode.square z) <
      Dist (traceAt k f G E n T b d r i u) (traceAt k f G E n T b d s j u) z m) :
    levelNorm m (weighted h z) z m ≤
      4 * delta m (composite k f G E n T b d u m h z) r s := by
  apply test_total (labels y G E n t b d u m h z r) (labels y G E n t b d u m h z s) p
  · exact image_norm m (wt_positive w l) (grid_size w _)
      (traceAtD y G E n t b d r i u) (bounded y G E n t b d u z r i)
  · intro j _
    exact (stream_kernel m (wt_positive w l) (grid_size w _) (traceAtD y G E n t b d r j u)
      (traceAtD y G E n t b d r i u) (bounded y G E n t b d u z r j)
      (bounded y G E n t b d u z r i)).2.1
  intro j q
  rw [dot_flip]
  exact far_estimate w l (traceAtD y G E n t b d r i u)
    (traceAtD y G E n t b d s j u) (bounded y G E n t b d u z r i)
    (bounded y G E n t b d u z s j) (e j q)

theorem separated_lower (y : Chart k f) (t : Indices M T) (g₀ : Chart d g) (l : 0 < d)
    (e : Separated k f G E n T b d L g) :
    ∃ u, Nonzero d u ∧ ∀ h, 0 < h → ∀ s, AE M (fun r =>
      ∃ a, ∀ m, a ≤ m → ∀ z, a ≤ z →
        levelNorm m (weighted h z) z m ≤
          4 * delta m (composite k f G E n T b d u m h z) r s) := by
  obtain ⟨a,_,w⟩ := e
  obtain ⟨p,v,q⟩ := (g₀.2.2 (Cyl (tag 1) d)).mp ⟨_,rfl⟩
  have x : Nonzero d (unword (g p)) := by
    rw [q]
    exact ⟨0,l,by rw [← agreeCyl (unword_cyl (Cyl (tag 1) d)) _ l,tag_bit,
      ite_eq_left (show (0:N M) < 1 from next 0)]⟩
  refine ⟨_,x,fun h j s => (w s).imp ?_⟩
  rintro r ⟨⟨i,g,h₀⟩,A⟩
  obtain ⟨a₀,f⟩ := A (threshold n h)
  refine ⟨S a₀,fun m u z t₀ => actual_far y t j (llt (zle a₀) (Sle.mp t₀)) g ?_⟩
  exact fun l a => f _ (.inr (Sle.mp u)) _ (.inr (Sle.mp t₀)) i l p p g a v v h₀ x

end Switch
end IU222FO.Decode
