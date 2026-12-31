import Directed.ClosedSampler
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000

namespace Observation
variable {F : Obs M} {μ : Real M → Real M → Real M} {w₀ : Fn M}
variable {E E₁ E₂ : Real M → Prop} {L : N M → Real M → Prop}
open FirstJump.Internal.Estimates
set_option maxHeartbeats 1600000
set_option maxRecDepth 4200

open Reading Predictor
variable {σ : Real M → Real M} {D₀ : FullClass M}
variable {K G₀ I I₀ : M.obj} {v v₀ : Γ → M.obj}

/-- Closed inner approximation for the output of an arbitrary internal
sampler, without assuming that it is everywhere continuous. -/
theorem full_compact (ad : AD M) (s : MapD σ) (e : law σ E) (k : N M) :
    ∃ V, (∀ y, safe V y → E y) ∧ Thin (fun x => OpenAt V 0 (σ x)) k := by
  let L₀ := fun i x => bit (σ x) (lo i) ≠ hi i
  have d : ChoiceDef M L₀ := fun i x => ((bitD (s x) i.lo).eq i.hi).neg
  obtain ⟨V,C,t,r⟩ := open_rows ad d (S k)
  obtain ⟨W,b,w⟩ := e (S k)
  let L₁ := fun x => OpenAt V 0 x ∨ OpenAt W (S k) x
  obtain ⟨U,u⟩ := solo_open (P:=L₁)
    (fun x => (openR _ _ x).or (openR _ _ x)) ((openO _ _).either (openO _ _))
  have v (x) (a : safe U x) (i z) : bit (σ x) i ≠ z ↔ OpenAt C (cp i z) x := by
    simpa only [L₀,lo_cp,hi_cp] using r x (fun p => a ((u _).mpr (.inl p))) (cp i z)
  obtain ⟨G,g⟩ := closed_image s v
  refine ⟨G,?_,(t.either (show Thin (OpenAt W (S k)) (S k) from ⟨W,b,fun _ => id⟩)).sub ?_⟩
  · intro y h
    obtain ⟨x,a,rfl⟩ := (g y).mp h
    exact not_not.mp (fun p => a ((u _).mpr (.inr (w x p))))
  intro x p
  exact (u x).mp (not_not.mp (fun a => (g _).mpr ⟨x,a,rfl⟩ p))

/-- The precision index can be increased to give a strict mass bound. -/
theorem small_compact (ad : AD M) (dc : DC M) (a : classD D₀) (f : FilterLaw D₀)
    (u : ¬∃ τ, MapD τ ∧ AC (law τ) D₀) (s : MapD σ) (k : N M) :
    ∃ V, D₀ (OpenAt V 0) ∧ Thin (fun x => OpenAt V 0 (σ x)) (S k) := by
  obtain ⟨E,d,t,r⟩ := singular_filter ad dc a f u s
  obtain ⟨V,v,h⟩ := full_compact ad s r (S k)
  exact ⟨V,f.upward _ _ d (openR _ _) t (fun x z => not_not.mp fun g => v x g z),h⟩

end Observation

end Directed
