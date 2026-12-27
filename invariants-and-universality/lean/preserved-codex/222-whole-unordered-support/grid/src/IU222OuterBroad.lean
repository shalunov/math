import IU222OuterThreshold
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


theorem hold_ae (g₀ : Chart d g) (l : 0 < d)
    (e : Separated k f G E n T b d L g) :
    ∃ u, ∀ h s, AE M (fun r => ∃ a, holds k f G E n T b d u h a s r) := by
  obtain ⟨a,_,w⟩ := e
  obtain ⟨p,v,q⟩ := (g₀.2.2 (Cyl (tag 1) d)).mp ⟨_,rfl⟩
  have x : Nonzero d (unword (g p)) := by
    rw [q]
    exact ⟨0,l,by rw [← agreeCyl (unword_cyl (Cyl (tag 1) d)) _ l,tag_bit,
      ite_eq_left (show (0:N M) < 1 from next 0)]⟩
  refine ⟨unword (g p),fun h s => (w s).imp ?_⟩
  rintro r ⟨⟨i,g,h₀⟩,A⟩
  obtain ⟨a₀,f⟩ := A (threshold n h)
  exact ⟨a₀,fun m t z l => ⟨i,g,fun j u => f m t z l i j p p g u v v h₀ x⟩⟩

theorem broad_from (y : Chart k f) (t : Indices M T)
    (e : Thin (fun s => ¬Thin (fun r => ¬holds k f G E n T b d u h a s r) (S 1)) (S 1))
    (w : 0 < h) (l : 0 < z) (j : a ≤ m) (q : a ≤ z) :
    Broad m (levelNorm m (weighted h z) z m) (composite k f G E n T b d u m h z) := by
  refine e.sub (fun s p g => p (g.sub (fun r v f => v ?_)))
  obtain ⟨i,g,x⟩ := f m j z q
  exact actual_far y t w l g x

theorem broad_cut (ad : AD M) (y : Chart k f) (t : Indices M T)
    (g₀ : Chart d g) (l : 0 < d) (e : Separated k f G E n T b d L g) :
    ∃ u, ∀ h, 0 < h → ∃ m, ∀ z, m ≤ z → 0 < z →
      Broad m (levelNorm m (weighted h z) z m) (composite k f G E n T b d u m h z) := by
  obtain ⟨u,q⟩ := hold_ae g₀ l e
  refine ⟨u,fun h w => ?_⟩
  obtain ⟨m,v⟩ := outer_cut ad y t (q h)
  exact ⟨m,fun z j p => broad_from y t v w p (refl _) j⟩

end Switch
end IU222FO.Decode
