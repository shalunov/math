import IU222SharedScale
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


/-- No separated observation system on the original tagged space. -/
theorem no_separation (ad : AD M) (o : Obstruction x n G C E) (y : Chart k f)
    (p : n ≤ pow k) (t : Indices M T) (g₀ : Chart d g) (v : 0 < d) :
    ¬ Separated k f G E n T b d L g := by
  intro e
  obtain ⟨u,r⟩ := broad_cut ad y t g₀ v e
  obtain ⟨a,w⟩ := enough d n
  obtain ⟨h,l,q⟩ := soft_cut ad o y p t b g₀ v a u
  obtain ⟨m,j⟩ := r h l
  obtain ⟨b₀,t₀⟩ := q m
  obtain ⟨z,x,y₀,y₁,_⟩ := common3 b₀ m m
  obtain ⟨q₀,q₁⟩ := t₀ z y₀ x
  exact inconsistent ad y G E t o.positive b d u m l x w (j z y₁ x) q₀ q₁

variable {U V₀ : N M → Real M → N M} {p₀ : Fn M}

def StraightThree (k : N M) (f : Fn M) (G : M.obj) (E : Real M) (n d : N M)
    (T U V₀ : N M → Real M → N M) :=
  let J := slots T U V₀
  Straight k f G E n J 0 d T ∧ Straight k f G E n J 0 (twice d) U ∧
    Straight k f G E n J d (twice d) V₀

theorem simultaneous (ad : AD M) (o : Obstruction x n G C E) (y : Chart k f)
    (p : n ≤ pow k) (g₀ : Chart d g) (b₀ : Chart (twice d) p₀)
    (t : Triple G E n d T U V₀) : StraightThree k f G E n d T U V₀ := by
  obtain ⟨x,a,b⟩ := t.outcome ad o y p g₀ b₀
  have v := tll t.positive (leP d d)
  exact ⟨x.resolve_right (no_separation ad o y p t.indices g₀ t.positive),
    a.resolve_right (no_separation ad o y p t.indices b₀ v),
    b.resolve_right (no_separation ad o y p t.indices b₀ v)⟩

end Switch
end IU222FO.Decode
