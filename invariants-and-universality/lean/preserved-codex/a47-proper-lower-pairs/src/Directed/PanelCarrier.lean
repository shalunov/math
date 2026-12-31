import Directed.EssentialCarrier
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

theorem output_panel (ad : AD M) (d : MapD σ) (e : Region M E) (b : N M) :
    ∃ t, approx (fun x => E (σ x)) (fun x => panel t (σ x)) b := by
  have h : Region M (fun x => E (σ x)) := fun x => e (d x)
  obtain ⟨n,P,p,l⟩ := observable_approx (E:=fun x => E (σ x)) ad d (univR M) h
    (fun x y _ _ q v => by change E (σ y); rwa [←q]) b
  let L₀ := fun y => P (Cyl y n)
  have r : Region M L₀ := fun x => p (cylD x (Num.const _))
  have z : Local n L₀ := fun x y a w => by unfold L₀; rwa [←cyl_eq a]
  obtain ⟨t,s⟩ := encode r z
  exact ⟨t,l.sub fun _ w => ⟨trivial,fun u => w (u.trans (s _).symm)⟩⟩

def fit (σ : Real M → Real M) (D₀ : FullClass M) (k t : N M) :=
  ∃ I, carrier σ D₀ (event M I) ∧
    approx (fun x => event M I (σ x)) (fun x => panel t (σ x)) (S k)

theorem fit_exists (ad : AD M) (dc : DC M) (d : MapD σ) (h : classD D₀)
    (s : FilterLaw D₀) (k : N M) : ∃ t, fit σ D₀ k t := by
  obtain ⟨E,e,g⟩ := least_full ad dc d h s
  obtain ⟨I,rfl⟩ := coded_event e
  obtain ⟨t,b⟩ := output_panel ad d e (S k)
  exact ⟨t,I,g,b⟩

theorem fit_error (q : Region M E) (a : carrier σ D₀ E)
    (s : fit σ D₀ k t) : approx (fun x => E (σ x)) (fun x => panel t (σ x)) k := by
  obtain ⟨I,v,h⟩ := s
  have r : approx (fun x => E (σ x)) (fun x => event M I (σ x)) (S k) :=
    (AE.mono (AE.both (a.2 _ (eventD M I) v.1) (v.2 _ q a.1))
      (fun _ p => Iff.intro p.1 p.2)) (S k)
  exact r.next h

end Observation

end Directed
