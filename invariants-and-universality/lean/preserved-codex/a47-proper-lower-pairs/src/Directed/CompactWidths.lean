import Directed.UniformRequests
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

variable {P₀ : N M → N M → Real M → Prop}

/-- Simultaneous bounds over the internal naturals by compactness
on one closed set of positive measure. No external sequence of choices. -/
theorem compact_widths (ad : AD M) (r : Requests M P₀)
    (a : ∀ i, AE (fun x => ∃ e, P₀ i e x)) :
    ∃ U, ∃ f : Fn M, Positive (safe U) ∧ Inside f ∧ (∀ i, 0 < f i) ∧
      ∀ i x, safe U x → ∃ e, e ≤ f i ∧ P₀ i e x := by
  let L₀ := fun i => P₀ (lo i) (hi i)
  have p : ChoiceDef M L₀ := fun i x => r i.lo i.hi x
  obtain ⟨W,C,l,g⟩ := open_rows ad p (S (S 1))
  have s : ChoiceDef M (fun i x => ∃ e, P₀ i e x) := by
    intro Γ A _ _ i x
    apply D.exN
    exact r i.up (Num.norm (V.last A)) x.up
  obtain ⟨V,b,q⟩ := all_fair ad s a (S (S 1))
  let E₀ := fun x => OpenAt W 0 x ∨ OpenAt V (S (S 1)) x
  obtain ⟨U,u⟩ := solo_open (P:=E₀)
    (fun x => (openR _ _ x).or (openR _ _ x)) ((openO _ _).either (openO _ _))
  have t : Positive (safe U) := positive_good ((l.either
    (show Thin (OpenAt V (S (S 1))) (S (S 1)) from ⟨V,b,fun _ => id⟩)).sub
      fun x h => (u x).mp (not_not.mp h))
  have w (i e x) (v : safe U x) : P₀ i e x ↔ OpenAt C (cp i e) x := by
    simpa only [L₀,lo_cp,hi_cp] using g x (fun y => v ((u x).mpr (.inl y))) (cp i e)
  have z (i) (x) (v : safe U x) : ∃ e, OpenAt C (cp i e) x := by
    have h : ∀ i, ∃ e, P₀ i e x := byContradiction fun y => v ((u x).mpr (.inr (q x y)))
    obtain ⟨e,m⟩ := h i
    exact ⟨e,(w i e x v).mp m⟩
  have y (i) : ∃ n, ∀ x, safe U x → ∃ e, e < n ∧ P₀ i e x := by
    obtain ⟨n,j⟩ := finite_subcover (z i)
    refine ⟨n,fun x v => ?_⟩
    obtain ⟨e,m,d⟩ := j x v
    exact ⟨e,m,(w i e x v).mpr d⟩
  obtain ⟨f,c⟩ := closed_bounds r y
  exact ⟨U,f,t,c⟩

end Observation

end Directed
