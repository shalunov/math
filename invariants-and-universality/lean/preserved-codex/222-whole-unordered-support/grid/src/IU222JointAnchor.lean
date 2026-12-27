import IU222NoSeparation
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
    {Y Z F : Real M → Real M}


open Directions
variable {U V₀ : N M → Real M → N M} {p₀ : Fn M} {m c h z l : N M}

def tracked (k : N M) (f : Fn M) (G : M.obj) (E : Real M) (n : N M)
    (T : N M → Real M → N M) (b d : N M) (L : N M → Real M → N M) (s r : Real M) :=
  ∀ i, i < n → ∀ v, Nonzero d v →
    Close (traceAt k f G E n T b d r i v) (sampleStream k f G E n T b d L s (L i r))

theorem generic_anchor (y : Chart k f) (t : Indices M T) (v : 0 < d)
    (g : Labeling G E n b d L) (e : Straight k f G E n T b d L) :
    AE M (fun s => AE M (tracked k f G E n T b d L s)) := by
  obtain ⟨a,W,h,_,p⟩ := e
  obtain ⟨m,_,_,q⟩ := g.cover
  have u : Nonzero d (tag 1) := ⟨0,v,by rw [tag_bit,ite_eq_left (show (0:N M) < 1 from next 0)]⟩
  apply (p.both q).imp
  rintro s ⟨A,B,_⟩
  apply (p.both q).imp
  rintro r ⟨R,_,J⟩ i l v w
  have j := select_at g.fixed.1 B (J i l)
  have z := A _ j.1 (tag 1) u
  rw [j.2] at z
  exact close_join (traceAtD y G E n t b d r i v)
    (traceAtD y G E n t b d s _ _) (fun z m => h (Num.const _) z m) (R i l v w) z

def togetherAt (k : N M) (f : Fn M) (G : M.obj) (E : Real M) (n d : N M)
    (T U V₀ : N M → Real M → N M) (g p : Fn M) (s r : Real M) :=
  let J := slots T U V₀
  OnTape k f G E n d T U V₀ g p r ∧
    tracked k f G E n J 0 d T s r ∧ tracked k f G E n J 0 (twice d) U s r ∧
    tracked k f G E n J d (twice d) V₀ s r

theorem joint_anchor (ad : AD M) (o : Obstruction x n G C E) (y : Chart k f)
    (p : n ≤ pow k) (g₀ : Chart d g) (b₀ : Chart (twice d) p₀)
    (z : ProfileResidue k f G E n d T U V₀ g p₀) :
    AE M (fun s => OnTape k f G E n d T U V₀ g p₀ s ∧
      AE M (togetherAt k f G E n d T U V₀ g p₀ s)) := by
  have t := z.labels
  obtain ⟨a,b,c⟩ := simultaneous ad o y p g₀ b₀ t
  have v := tll t.positive (leP d d)
  have j := generic_anchor y t.indices t.positive t.single a
  have l := generic_anchor y t.indices v t.double b
  have w := generic_anchor y t.indices v t.stagger c
  exact z.together.both (((j.both l).both w).imp (fun _ u =>
    z.together.both (u.1.1.both (u.1.2.both u.2))))

end Switch
end IU222FO.Decode
