import Directed.RootExperiment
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

theorem evaluation {Z : Γ → Real M → Prop} (h : Coded F) (r : RV A x)
    (q : ∀ a, Region M (Z a))
    (z : D A.up.up (fun p => Z p.1.1 (view M p.2))) :
    D A (fun a => F (x a) (Z a)) := by
  have d : D A (fun a => ∃ I, F (x a) (event M I) ∧ ∀ y, event M I y ↔ Z a y) := by
    apply D.ex
    apply (h r.up (V.last _)).and
    apply allR
    exact ((RV.view (V.last A.up)).v.mem (V.last A).up).iff z
  apply d.congr
  intro a
  constructor
  · rintro ⟨I,p,u⟩
    rwa [←show event M I = Z a from funext fun y => propext (u y)]
  intro p
  obtain ⟨I,w⟩ := coded_event (q a)
  exact ⟨I,by rw [w]; exact p,fun _ => by rw [w]⟩

theorem joint_coded (g : DegreeMap J) (h : Coded F) (P : Real M) : Coded (joint J F P) := by
  intro Γ A _ v x e
  apply allR
  let r := RV.view (V.last A)
  apply (rootD g P x.up r).imp
  apply evaluation (Z:=fun p y => event M (v p.1) (join (view M p.2) y)) h x.up
  · intro a Γ' A' y y₀; exact (RV.join (RV.const _) y₀).v.mem (V.const _)
  exact (r.up.up.join (RV.view (V.last _))).v.mem e.up.up.up

theorem joint_invariant (g : DegreeMap J) (h : ∀ X Y, degree X = degree Y → Same (F X) (F Y))
    (P : Real M) (X Y : Real M) (e : degree X = degree Y) :
    Same (joint J F P X) (joint J F P Y) := by
  intro E d
  have r (R) : Region M (fun y => E (join R y)) := fun y => d ((RV.const R).join y)
  unfold joint Root
  rw [g.2.2 X Y e]
  exact ⟨fun u R v => (h X Y e _ (r R)).mp (u R v),fun u R v => (h X Y e _ (r R)).mpr (u R v)⟩

theorem joint_stable (p : StableLabel J X) (q : StableAt F X) (P : Real M) :
    StableAt (joint J F P) X := by
  apply (p.both q).mono
  rintro Y ⟨e,s⟩ E d
  have r (R) : Region M (fun y => E (join R y)) := fun y => d ((RV.const R).join y)
  unfold joint Root
  rw [e]
  exact ⟨fun u R v => (s _ (r R)).mp (u R v),fun u R v => (s _ (r R)).mpr (u R v)⟩

end Observation

end Directed
