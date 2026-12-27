import IU222PenaltyBank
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

def reliable (k : N M) (f : Fn M) (G : M.obj) (E : Real M) (n : N M)
    (J : N M → Real M → N M) (o d : N M) (L : N M → Real M → N M) (s r : Real M) :=
  ∀ a, controlled (Domain k f n E) (debit k f G E n J o d L s a)
    (due k f G E n J o d L s a) r

theorem reliableD (y : Chart k f) (G : M.obj) (E : Real M) (n : N M) (t : Indices M J₀)
    (o d : N M) (e : Indices M L) (s : Real M) :
    Region M (reliable k f G E n J₀ o d L s) := by
  have a : Bundle M (debit k f G E n J₀ o d L s) :=
    bundle_debit (domainD y n E) (residualD k) (pickedD y G t) o d (guideD y G E n t o d e s)
  have b : Bundle M (due k f G E n J₀ o d L s) :=
    bundle_due (domainD y n E) (residualD k) (pickedD y G t) o d (guideD y G E n t o d e s)
  intro Γ A r x
  let i := Num.norm (V.last A)
  exact D.allN ((domainD y n E x.up).imp
    ((D.exN (cappedBundleD a i.up (Num.norm (V.last _)) x.up.up)).imp (dueBundleD b i x.up)))

theorem guide_penalty (ad : AD M) (y : Chart k f) (G : M.obj) (E : Real M)
    (l : n ≤ pow k) (t : Indices M J₀) (o d : N M) (e : Indices M L)
    (u : KnownLabel J₀ L) (s : Real M) :
    AE M (fun r => ∀ i, i < n → reliable k f G E n J₀ o d L s (install (f i) r)) := by
  have v : ChoiceDef M (fun i r => reliable k f G E n J₀ o d L s (install (f i) r)) :=
    fun i r => reliableD y G E n t o d e s (installD ((FnV.fixed y.1).call i) r)
  have h : AE M (reliable k f G E n J₀ o d L s) :=
    simultaneous_penalty ad (domainD y n E) (residualD k) (pickedD y G t) o d
      (guideD y G E n t o d e s) (guide_range y G E n t o d L s)
      (guide_known k f G E n o d u s)
  apply (uniform_iff ad y l v).mp
  apply h.imp
  intro r j _
  rwa [chart_round y]

def Penalized (k : N M) (f : Fn M) (G : M.obj) (E : Real M) (n : N M)
    (J : N M → Real M → N M) (o d : N M) (L : N M → Real M → N M) (s r : Real M) :=
  Switch.tracked k f G E n J o d L s r ∧
  ∀ i, i < n → ∀ a, Level d a →
    (∃ c, Capped (debit k f G E n J o d L s a) c (install (f i) r)) ∧
    CoBound (due k f G E n J o d L s a) (install (f i) r)

theorem pay (y : Chart k f) (l : n ≤ pow k) (t : Indices M J₀) (p : Chart d g)
    (e : Indices M L) (u : Safe E r) (v : Switch.tracked k f G E n J₀ o d L s r)
    (w : ∀ i, i < n → reliable k f G E n J₀ o d L s (install (f i) r)) :
    Penalized k f G E n J₀ o d L s r := by
  refine ⟨v,fun i j a h => ?_⟩
  have q := debit_capped y t p e l j h v
  have r₀ : Domain k f n E (install (f i) r) := by
    rw [Domain,(chart_install y (tll j l) r).1,(chart_install y (tll j l) r).2]
    exact ⟨j,u⟩
  exact ⟨q,w i j a r₀ q⟩

end Stopping
end IU222FO.Decode
