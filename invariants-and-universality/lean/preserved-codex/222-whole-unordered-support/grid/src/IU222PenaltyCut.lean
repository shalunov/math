import IU222JointPenalty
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

open Likelihood
variable {p₀ : Fn M}

def Obstacle (k : N M) (f : Fn M) (G : M.obj) (E : Real M) (n d : N M)
    (T U V : N M → Real M → N M) (g p : Fn M) :=
  let J := slots T U V
  ProfileResidue k f G E n d T U V g p ∧
  Switch.StraightThree k f G E n d T U V ∧
  AE M (fun s => OnTape k f G E n d T U V g p s ∧
    AE M (Full k f G E n d T U V g p s)) ∧
  ∃ i, i < n ∧ ∀ Q, AE M Q → ∃ s, Q s ∧ OnTape k f G E n d T U V g p s ∧
    ∀ H, AE M H → ∃ r, H r ∧ Full k f G E n d T U V g p s r ∧
      ResidualPath (Domain k f n E) (residual k) (picked k f G J) r (received G J i r) d

theorem charged_obstacle (ad : AD M) (e : Obstruction x n G C E) (y : Chart k f)
    (l : n ≤ pow k) (p : Chart d g) (b : Chart (twice d) p₀)
    (z : ProfileResidue k f G E n d T₀ U₀ V₀ g p₀) :
    Obstacle k f G E n d T₀ U₀ V₀ g p₀ := by
  have w := joint_penalty ad e y l p b z
  obtain ⟨i,j,h⟩ := z.persistent
  refine ⟨z,Switch.simultaneous ad e y l p b z.labels,w,i,j,fun Q q => ?_⟩
  obtain ⟨s,⟨u,v,g⟩,_⟩ := h _ (q.both w)
  refine ⟨s,u,v,fun H d => ?_⟩
  obtain ⟨r,⟨b,c⟩,_,a⟩ := h _ (d.both g)
  exact ⟨r,b,c,a⟩

theorem support_or_penalty (M : Model.{u}) (ad : AD M) :
    (FiniteSlices M ∧ Unordered M ∧ Singleton M) ∨
    ∃ x n G C E k f, Remaining (M:=M) x n G C E k f ∧
      ∀ d, 0 < d → pow (S n) < pow d → eight M < pow d →
        ∃ g p T U V, Chart d g ∧ Chart (twice d) p ∧ Obstacle k f G E n d T U V g p := by
  rcases support_or_persistent M ad with h|⟨x,n,G,C,E,k,f,r⟩
  · exact .inl h
  refine .inr ⟨x,n,G,C,E,k,f,r,fun d l s v => ?_⟩
  obtain ⟨g,p,T,U,V,a,b,w⟩ := r.systems d l s v
  exact ⟨g,p,T,U,V,a,b,charged_obstacle ad r.problem r.chart r.size a b w⟩

end Stopping
end IU222FO.Decode
