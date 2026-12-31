import Directed.DualCompact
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

def further (i : N M) := S (S (S (S (S i))))

theorem five_double (i : N M) : pow (further i) = 32 * pow i := by
  unfold further
  rw [dbl_pow,dbl_pow,dbl_pow,dbl_pow,dbl_pow]
  grind only

theorem two_errors (i : N M) :
    Dyad.unit (S i) + Dyad.unit (further i) ≤ (⟨17,further i⟩ : Dyad M) := by
  have e : (Dyad.unit (S i)).At (further i) 16 := by
    change pow (further i) = stretch 16 (S i)
    rw [five_double,stretch_eq,dbl_pow]
    grind only
  have u : (Dyad.unit (further i)).At (further i) 1 := Dyad.own _
  apply ((e.add u).le (Dyad.own _)).mpr
  change plus (16 : N M) 1 ≤ 17
  left
  rw [plus_eq]
  grind only

theorem cover_errors (d : Region M E) (p : Local m E)
    (a : Thin E₁ (S i)) (b : Thin E₂ (further i))
    (c : ∀ x, E x → E₁ x ∨ E₂ x) : 32 * pow i * size E m ≤ 17 * pow m := by
  obtain ⟨U,h,r⟩ := a
  obtain ⟨V,g,q⟩ := b
  obtain ⟨j,l,s⟩ := compact_union d p (fun x v => (c x v).imp (r x) (q x))
  have u : vol (stage U (S i) j) j ≤ Dyad.unit (S i) := (bound_iff _ _).mp h j
  have v : vol (stage V (further i) j) j ≤ Dyad.unit (further i) := (bound_iff _ _).mp g j
  have z := Dyad.le_le (vol_union d (stageR _ _ _) (stageR _ _ _) p l s)
    (Dyad.le_le (Dyad.mono u v) (two_errors i))
  change stretch (size E m) (further i) ≤ stretch 17 m at z
  rw [stretch_eq,stretch_eq,five_double] at z
  exact ll z (.inl (by grind only))

end Game

end Observation

end Directed
