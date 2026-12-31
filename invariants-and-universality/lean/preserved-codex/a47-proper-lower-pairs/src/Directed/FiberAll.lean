import Directed.FiberPull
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

variable {g : Real M → Real M} {A₁ : Real M → Real M → Prop}

theorem event_pull (ad : AD M) (h : Frame σ f) (v : MapD g) (d : Region M E) :
    AE (fun x => certified σ f (σ x) (g (σ x)) →
      law (decodeLaw (g (σ x))) E → E x) := by
  intro n
  obtain ⟨U,C,p,w⟩ := open_rows (P:=fun _ => E) ad (fun _ x => d x) (S n)
  obtain ⟨V,l⟩ := solo_open (P:=fun x => OpenAt U 0 x ∨ OpenAt C 0 x)
    (fun x => (openR _ _ x).or (openR _ _ x)) ((openO _ _).either (openO _ _))
  have b (x) (u : E x) : OpenAt V 0 x := (l x).mpr
    (or_iff_not_imp_left.mpr fun a => (w x a 0).mp u)
  apply (p.either (open_pull ad h v V (S n))).sub
  intro x a
  apply or_iff_not_imp_left.mpr
  intro q t
  apply a
  intro c r
  exact (w x q 0).mpr (((l x).mp (t c (AE.mono r fun _ z => b _ z))).resolve_left q)

theorem joint_pull (ad : AD M) (h : Frame σ f) (v : MapD g) (d : BiRegion M A₁) :
    AE (fun x => certified σ f (σ x) (g (σ x)) →
      law (decodeLaw (g (σ x))) (A₁ (σ x)) → A₁ (σ x) x) := by
  have e : Region M (fun x => A₁ (σ x) x) := fun x => d (h.map x) x
  apply (event_pull (E:=fun x => A₁ (σ x) x) ad h v e).mono
  intro x p c q
  apply p c
  apply (AE.both (c ⟨x,rfl⟩).1 q).mono
  rintro y ⟨a,b⟩
  exact a.symm ▸ b

end Game

end Observation

end Directed
