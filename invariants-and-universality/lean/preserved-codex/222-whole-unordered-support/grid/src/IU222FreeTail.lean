import IU222EventualBand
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

open IU863.Labels.Walsh Lean.Grind.OrderedRing
open Switch (nweight)
set_option maxHeartbeats 9000000
variable {W₀ : N M → N M → Real M → N M}

open Likelihood

variable {p₀ : Fn M}

def FreeTail (P : Real M → Prop) (X Y : Real M → Real M) (d : N M) (g : Fn M)
    (r : Real M) :=
  P r ∧ RiskBound P X Y 0 d g r ∧ Overshoot P X Y (X r) (Y r) ∧
    ∃ j, ∀ i, j ≤ i → cold P X Y 0 d i r ∧
      Part P X Y (X r) (Y r) (baseAt 0 d i) d 1 (twice (pow d))

theorem free_from_bands (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (w : Chart d g) (t : Chart (twice d) p₀) (v : eight M < pow d)
    (a : P r) (j : RiskBound P X Y 0 d g r) (k : RiskBound P X Y 0 (twice d) p₀ r)
    (l : RiskBound P X Y d (twice d) p₀ r) (s : ResidualPath P X Y (X r) (Y r) d) :
    FreeTail P X Y d g r := by
  have u : ThreeBands P X Y (X r) (Y r) d :=
    ⟨band_tail p x y w j,band_tail p x y t k,band_tail p x y t l⟩
  obtain ⟨b,e⟩ := neighbors p x y v s.1 u
  obtain ⟨c,h⟩ := low_of_misses p x y v s.1 u s.2.2.1
  exact ⟨a,j,s.2.1,plus b c,fun i r =>
    ⟨fun q => s.2.2.1 (late_of_one p x y e (ll (leP _ _) r) q),(h i (ll (leQ _ _) r)).1⟩⟩

theorem free_witness (ad : AD M) (y : Chart k f) (v : n ≤ pow k)
    (w : Chart d g) (t : Chart (twice d) p₀) (l : eight M < pow d)
    (h : Obstacle k f G E n d T₀ U₀ V₀ g p₀) (a : Region M Q) (b : AE M Q) :
    ∃ r, Q r ∧ FreeTail (Domain k f n E) (residual k) (picked k f G (slots T₀ U₀ V₀)) d g r := by
  have u := h.1.labels
  obtain ⟨i,j,H⟩ := h.2.2.2
  obtain ⟨s,_,_,q⟩ := H _ (ae_all (fun _ => True.intro))
  have m : ChoiceDef M (fun i r => Q (install (f i) r)) :=
    fun i r => a (installD ((FnV.fixed y.1).call i) r)
  have B := (uniform_iff ad y v (Q:=fun i r => Q (install (f i) r)) m).mp (b.imp (fun r c _ => by change Q (install (f (label k f r)) (residual k r)); rwa [chart_round y]))
  have j₀ := installed_norm ad y G E v u.indices 0 w
  have j₁ := installed_norm ad y G E v u.indices 0 t
  have j₂ := installed_norm ad y G E v u.indices d t
  obtain ⟨r,⟨b,z₀,z₁,z₂⟩,⟨f₀,a₀,a₁,a₂,c,h₀,h₁,h₂⟩,e⟩ :=
    q _ (B.both (j₀.both (j₁.both j₂)))
  have x := f₀.1.1
  have l₀ := risk_of_paid y v u.indices w u.single.fixed.1 a₀ h₀ x j (z₀ i j)
  have l₁ := risk_of_paid y v u.indices t u.double.fixed.1 a₁ h₁ x j (z₁ i j)
  have l₂ := risk_of_paid y v u.indices t u.stagger.fixed.1 a₂ h₂ x j (z₂ i j)
  obtain ⟨p₁,p₂⟩ := chart_install y (tll j v) r
  refine ⟨_,b i j,free_from_bands (domainD y n E) (residualD k) (pickedD y G u.indices)
    w t l ?_ l₀ l₁ l₂ ?_⟩
  · rw [Domain,p₁,p₂]; exact ⟨j,x⟩
  simp only [picked,observe,p₁,p₂]
  exact e

end Stopping
end IU222FO.Decode
