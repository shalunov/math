import IU222CommonPenalty
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


namespace Stopping
set_option maxHeartbeats 6500000
variable {P Q U : Real M → Prop} {X Y : Real M → Real M} {J F H : Real M → N M}
    {T : N M → Real M → Prop} {B R : N M → Real M → N M}
    {a b c d i j k m n o l q z : N M} {r s : Real M}


open Directions
variable {G : M.obj} {x C E u v : Real M} {f g : Fn M}
    {J₀ L T₀ U₀ V₀ : N M → Real M → N M} {W : Stream M} {h : N M}

variable {p₀ : Fn M}

def Full (k : N M) (f : Fn M) (G : M.obj) (E : Real M) (n d : N M)
    (T U V : N M → Real M → N M) (g p : Fn M) (s r : Real M) :=
  let J := slots T U V
  OnTape k f G E n d T U V g p r ∧
  Paid k f G E n J 0 d T s r ∧ Paid k f G E n J 0 (twice d) U s r ∧
  Paid k f G E n J d (twice d) V s r ∧
  ∃ q, Ceiling k f G E n J 0 d T s r q ∧ Ceiling k f G E n J 0 (twice d) U s r q ∧
    Ceiling k f G E n J d (twice d) V s r q

theorem joint_penalty (ad : AD M) (e : Obstruction x n G C E) (y : Chart k f)
    (l : n ≤ pow k) (p : Chart d g) (b : Chart (twice d) p₀)
    (z : ProfileResidue k f G E n d T₀ U₀ V₀ g p₀) :
    AE M (fun s => OnTape k f G E n d T₀ U₀ V₀ g p₀ s ∧
      AE M (Full k f G E n d T₀ U₀ V₀ g p₀ s)) := by
  have u := z.labels
  obtain ⟨f₀,f₁,f₂⟩ := three_labels T₀ U₀ V₀
  apply (Switch.joint_anchor ad e y l p b z).imp
  rintro s ⟨j,w⟩
  have a₀ := guide_penalty ad y G E l u.indices 0 d u.single.fixed.1 f₀ s
  have a₁ := guide_penalty ad y G E l u.indices 0 (twice d) u.double.fixed.1 f₁ s
  have a₂ := guide_penalty ad y G E l u.indices d (twice d) u.stagger.fixed.1 f₂ s
  refine ⟨j,(w.both (a₀.both (a₁.both a₂))).imp ?_⟩
  rintro r ⟨⟨o,v₀,v₁,v₂⟩,g₀,g₁,g₂⟩
  have t₀ := paid_at y l u.indices p u.single.fixed.1 o.1.1 v₀ g₀
  have t₁ := paid_at y l u.indices b u.double.fixed.1 o.1.1 v₁ g₁
  have t₂ := paid_at y l u.indices b u.stagger.fixed.1 o.1.1 v₂ g₂
  obtain ⟨q₀,h₀⟩ := common_penalty y u.indices p u.single.fixed.1 t₀
  obtain ⟨q₁,h₁⟩ := common_penalty y u.indices b u.double.fixed.1 t₁
  obtain ⟨q₂,h₂⟩ := common_penalty y u.indices b u.stagger.fixed.1 t₂
  obtain ⟨q,_,l₀,l₁,l₂⟩ := Switch.common3 q₀ q₁ q₂
  exact ⟨o,t₀,t₁,t₂,q,ceiling_mono h₀ l₀,ceiling_mono h₁ l₁,ceiling_mono h₂ l₂⟩

end Stopping
end IU222FO.Decode
