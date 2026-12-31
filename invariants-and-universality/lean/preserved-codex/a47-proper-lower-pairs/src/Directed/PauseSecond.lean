import Directed.PausePin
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

namespace Game
variable {a₀ b₀ : Γ → Fn M} {r : Γ → N M}
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid RR.Internal.Cubical
open FirstJump.Transfer.Internal (plus_eq)
variable {a₁ b₁ c₁ d₁ u v w₁ : N M} {f₁ g₁ : Fn M} {U₀ : N M → Prop}
set_option maxHeartbeats 2300000
set_option maxRecDepth 4900

def secure (H : M.obj) (f : Fn M) (X Y : Real M) :=
  ∃ k, ∀ i, k < i → ¬freeAt H f X Y i

theorem queryD (h : Inside f) (u : RV A x) : FnV A (fun z => query f (x z)) :=
  let i := Num.norm (V.last A)
  driveD h u.up i (notesD h u.up i)

theorem freeD (h : Inside f) (H : M.obj) (u : RV A x) (v : RV A y) (i : Num A p) :
    D A (fun z => freeAt H f (x z) (y z) (p z)) := by
  apply D.exR
  let t := RV.view (V.last A)
  let q := reportD h u.up
  exact (accurateD (queryD h u.up) q t).and
    ((((expiryD H v i).le ((FnV.fixed (threshold_in h)).call i)).up.or
      (collisionD H (stakesD q) v.up i.up t)).neg)

theorem secureD (h : Inside f) (H : M.obj) : BiRegion M (secure H f) := by
  intro Γ A _ _ x y
  apply D.exN
  apply D.allN
  let i := Num.norm (V.last A.up)
  exact ((Num.norm (V.last A)).up.lt i).imp (freeD h H x.up.up y.up.up i).neg

theorem secure_full (ad : AD M) (t : tested D₀) (h : Inside f) (H : M.obj) :
    AE (fun X => D₀ (secure H f X)) := by
  apply t _ (secureD h H)
  intro Y
  exact summable_avoid ad (L:=fun i X => freeAt H f X Y i)
    (fun i x => freeD h H x (RV.const _) i) (pin_price h H Y)

theorem bounded_expiry (ad : AD M) (a : classD D₀) (d : FilterLaw D₀) (t : tested D₀)
    (H : M.obj) : ∃ g, Inside g ∧ D₀ (lateBound H g) := by
  apply byContradiction
  intro u
  obtain ⟨f,h,w⟩ := pause_strategy (H:=H) ad a d t (fun g e v => u ⟨g,e,v⟩)
  obtain ⟨X,p⟩ := AE.exists_mem (secure_full ad t h H)
  obtain ⟨R,c,b⟩ := w _ _ (query_in h X) (report_in h X) (driven h X)
  obtain ⟨z,e⟩ := (threshold_in h).repr
  apply b z
  rw [← e]
  apply d.upward _ _ (fun y => secureD h H (RV.const X) y)
    (fun y => outlookD H (stakesD (FnV.fixed (report_in h X)))
      (RV.const R) (FnV.fixed (threshold_in h)) y) p
  rintro Y ⟨k,q⟩
  exact ⟨k,fun i l => byContradiction fun r => q i l ⟨R,c,r⟩⟩

end Game

end Observation

end Directed
