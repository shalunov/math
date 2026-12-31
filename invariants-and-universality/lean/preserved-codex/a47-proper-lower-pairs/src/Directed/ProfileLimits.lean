import Directed.FairProduct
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

def allHard (P : Track M) := ∃ m, ∀ n, m ≤ n → hard P n
def allSoft (P : Track M) := ∃ m, ∀ n, m ≤ n → ¬hard P n

theorem zero_charge (ω : N M) : chargeAt 1 2 1 2 ω = 0 := by
  have z := (charge_spec 1 2 1 2 ω (PrefixGap.two_pos _) (PrefixGap.two_pos _)).1
  rw [show diff ((1:N M)*2) (1*2) = 0 from diff_unique (.inl (by grind only))] at z
  have p : 0 < (2:N M)*2 := mul_pos (PrefixGap.two_pos _) (PrefixGap.two_pos _)
  apply anti _ (zle _)
  apply dropR (mul_pos p p)
  apply pad _ _ _ z
  grind only

theorem soft_bill (a : allSoft P₁) : LimitedBill (code P₁) (fair M) := by
  obtain ⟨m,v⟩ := a
  refine ⟨m,fun n => ⟨0,fun j _ => ?_⟩⟩
  let g := bill (code P₁) (fair M) j j (pow n)
  have d : Inside g := bill_in _ _ _ _ _
  have u (k) : sigma k g ≤ k * pow n :=
    sigma_mono d (inside_const (pow n)) (fun i _ => charge_cap
      ((code_proper P₁) j i).1 ((fair_proper M) j i).1
      ((code_proper P₁) j i).2 ((fair_proper M) j i).2 _)
  rcases total n m with h|h
  · exact ll (u n) (mul_rle h _)
  obtain ⟨k,e⟩ := apart (le_of_lt h)
  have y : sigma (plus m k) g ≤ m * pow n := by
    apply IU823FO.D.ind (r:=fun k => sigma (plus m k) g ≤ m * pow n) _ _ _ k
    · exact (sigmaD ((Num.const m).add (Num.norm (V.root M))) (FnV.fixed d)).le (Num.const _)
    · rw [p0];exact u m
    intro t z
    have c : g (plus m t) = 0 := by
      change chargeAt 1 (divisor P₁ (plus m t)) 1 2 (pow n) = 0
      rw [divisor,ite_eq_right (v _ (leP _ _)),zero_charge]
    rw [ps,sigmaS d,c,p0]
    exact z
  change sigma n g ≤ _
  exact ll (.inl (congrArg (fun y => sigma y g) e)) y

theorem soft_energy (h : Inside f) (v : follows (trial h i X) P₁) (u : allSoft P₁) :
    ∃ e, finiteEnergy f i e X :=
  finite_energy h (LimitedBill.trans (trial_live h _ _) (proper_active (code_proper P₁))
    (proper_active (fair_proper M)) v.1 (soft_bill u))

theorem unit_majority (a : 0 < a₂) (v : closeCounts a₁ a₂ 1 1 4) : a₂ < ev a₁ := by
  unfold closeCounts at v
  apply (total _ _).resolve_left
  intro t
  unfold ev at t
  rw [plus_eq] at t
  have w := mul_lle 4 (diff_bounds (a₁*1) (1*a₂)).2
  apply nlt _ a
  apply pad _ _ _ (add_bound w (add_bound (mul_lle 2 t) v))
  grind only

theorem hard_wins (h : Inside f) (v : follows (trial h i X) P₁) (u : allHard P₁) :
    ∃ m, ∀ n, m ≤ n → Strong f i X (times n 1) 1 := by
  obtain ⟨c,s⟩ := u
  obtain ⟨m,r⟩ := v.2 4
  refine ⟨plus m c,fun n y => ?_⟩
  obtain ⟨l,w⟩ := r n (ll (leP _ _) y)
  rw [times_one]
  refine ⟨plus l (S n),fun j t => ?_⟩
  have g := w j (ll (leP _ _) t)
  change closeCounts (wt f i X j (S n)) (wt f i X j n) 1 (divisor P₁ n) 4 at g
  rw [divisor,ite_eq_left (s _ (ll (leQ _ _) y))] at g
  have a := unit_majority (wt_pos h _ _ _ _) g
  have b := ll (ll (leQ _ _) t) (leP j (lo (f j)))
  unfold wins
  rw [show plus n 1 = S n by rw [plus_eq,PrefixGap.succ_add];grind only,
    overlap_move _ _ _ _ ((node_agree f j X).mono (ll (le_of_lt (next _)) b)),
    overlap_move _ _ _ _ ((node_agree f j X).mono b)]
  exact a

end Binary

end Directed
