import Directed.EffectiveFubini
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
open LeastPredecessor.Internal IU8114.Finite FirstJump.Minima.Internal _root_.Edge
variable {T₀ : N M → N M → Real M → Prop}

def lessPart (E₁ E₂ : Real M → Prop) (Y : Real M) := E₁ Y ∧ ¬E₂ Y

theorem lessPartR (p : Region M E₁) (q : Region M E₂) :
    Region M (lessPart E₁ E₂) := fun x => (p x).and (q x).neg

theorem lessPartL (p : Local n E₁) (q : Local n E₂) :
    Local n (lessPart E₁ E₂) :=
  fun _ _ h z => ⟨p _ _ h z.1,fun v => z.2 (q _ _ (flip h) v)⟩

theorem plus_part (p : Region M E₁) (q : Region M E₂) (l : Local n E₁) :
    size (fun x => E₁ x ∨ E₂ x) n = plus (size E₁ n) (size (lessPart E₂ E₁) n) := by
  apply size_add p (lessPartR q p) l (fun _ a b => b.2 a)
  intro x
  exact ⟨fun v => or_iff_not_imp_left.mpr fun b => ⟨v.resolve_left b,b⟩,fun h => h.imp id And.left⟩

def atleast (E : Real M → Prop) (n k i : N M) :=
  stretch i n ≤ stretch (size E n) k

theorem atleast_move (p : Region M E) (l : Local n E) (m : N M) :
    atleast E (plus n m) k i ↔ atleast E n k i := by
  unfold atleast
  rw [size_scale p l,stretch_swap (size E n),stretch_assoc]
  exact ⟨cancel_stretch,stretch_mono _⟩

theorem gain_thin (p : Region M E₁) (q : Region M E₂) (a : Local n E₁) (b : Local n E₂)
    (e : atleast E₁ n (S k) i) (z : ¬atleast E₂ n (S k) (S i))
    (v : Thin (lessPart E₁ E₂) (S k)) : Thin (lessPart E₂ E₁) k := by
  have t := clopen_price (lessPartR p q) (lessPartL a b) v
  have h := (total _ _).resolve_left z
  have u : stretch (size E₂ n) (S k) ≤ plus (stretch i n) (pow n) := by
    rw [show S i = plus i 1 by rw [show (1:N M)=S 0 from rfl,ps,p0],stretch_add] at h
    exact le_of_lt h
  have c := (plus_part p q a).symm.trans
    ((congrArg (fun E => size E n) (funext fun _ => propext or_comm)).trans (plus_part q p b))
  apply clopen_thin (lessPartR q p) (lessPartL b a)
  have y := sum_mono u t
  rw [← stretch_add,← c,stretch_add,show plus (plus (stretch i n) (pow n)) (pow n) = plus (stretch i n) (plus (pow n) (pow n)) by simp only [plus_eq];grind only] at y
  have x := drop_add (ll (monoL _ e) y)
  rw [stretch_s] at x
  exact (total _ _).resolve_right fun g => nlt x (llt (monoL _ (le_of_lt g)) (strictR _ g))

end Game

end Observation

end Directed
