import Directed.TwistTest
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

namespace Binary
open Predictor Tensor RR.Internal.Reading
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid
open FirstJump.Transfer.Internal (plus_eq)
variable {a₁ a₂ b₁ b₂ x₁ x₂ α β γ δ ε ρ ξ θ ζ η ω χ ν μ κ : N M}
set_option maxHeartbeats 2500000
set_option maxRecDepth 4800
variable {r s₁ s₂ h₁ h₂ l₁ l₂ z₁ z₂ W₁ c₁ c₂ : N M}
variable {P₁ P₂ : Track M} {D₀ : Real M → Prop} {Φ : Real M → Real M}
variable {τ : N M → Real M → N M} {S₀ : N M → Real M → Real M}
open PrefixGap
variable {g : Fn M}

def event (P : Track M) (r j : N M) :=
  PrefixGap.residue (S j) = r ∧ hard P (S j) ∧ ¬hard P (S (S j))

def forecast (P Q : Track M) (r : N M) (X : Real M) :=
  ∃ m, ∀ j, m ≤ j → event P r j → (bit X j = 1 ↔ ¬hard Q (S j))

theorem transition (h : Inside f) (l : i < k) (v : S (S n) ≤ j)
    (a : PrefixGap.residue n = r)
    (p : closeCounts (wt (turn f r k) i X j (S n)) (wt (turn f r k) i X j n) 1 1 16)
    (q : closeCounts (wt (turn f r k) i X j (S (S n))) (wt (turn f r k) i X j (S n)) 1 2 16)
    (w : closeCounts (wt f i (twist r X) j (S n)) (wt f i (twist r X) j n) 1 (divisor P₁ n) 16) :
    gate r X n ↔ ¬hard P₁ n := by
  have y := le_of_lt (Sle.mp v)
  have z := le_of_lt (Sle.mp y)
  have b := wt_pos (turn_in h r k) i X j n
  rw [twist_wt h l X r z] at p b
  rw [twist_wt h l X r y] at p q
  rw [twist_wt h l X r v] at q
  rw [wt_plain y,wt_plain z] at w
  let u := viewAt f j i (twist r X)
  have d : Region M (Predictor.cell f j i u) := cellR h j i u
  have s := cellL f j i u
  have t := twist_branch d s (ll y (leP _ _)) (safe_parent a) X
  exact gate_test b p q (twist_parent d s (ll z (leP _ _)) (safe_parent a) X) w t.1 t.2

theorem predicts (h : Inside f) (l : i < k)
    (a : near (trial (turn_in h r k) i X) (code P₁))
    (b : near (trial h i (twist r X)) (code P₂)) :
    forecast P₁ P₂ r X := by
  obtain ⟨m,u⟩ := a 16
  obtain ⟨n,v⟩ := b 16
  refine ⟨plus m n,fun j d e => ?_⟩
  obtain ⟨s,t,z⟩ := e
  have y := ll (ll (leP _ _) d) (le_of_lt (next j))
  obtain ⟨L,g⟩ := u _ y
  obtain ⟨H,w⟩ := u _ (ll y (le_of_lt (next _)))
  obtain ⟨K,o⟩ := v _ (ll (ll (leQ _ _) d) (le_of_lt (next _)))
  let J := plus (plus L H) (plus K (S (S (S j))))
  have p := g J (ll (leP _ _) (leP _ _))
  have q := w J (ll (leQ _ _) (leP _ _))
  have c := o J (ll (leP _ _) (leQ _ _))
  simp only [approx,code,divisor,ite_eq_left t,ite_eq_right z] at p q
  have x := transition (P₁:=P₂) h l (ll (leQ _ _) (leQ _ _)) s p q c
  have k : IU823FO.cut (S j) 1 = j := by
    rw [show S j = plus 1 j by rw [succ_add,plus_eq],cut_plus]
  have f : trig 1 r (S j) := ⟨Sle.mpr (ltS.mpr (zle _)),s⟩
  simpa only [gate,f,true_and,k] using x

end Binary

end Directed
