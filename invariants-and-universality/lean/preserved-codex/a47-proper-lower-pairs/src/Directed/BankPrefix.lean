import Directed.BankTail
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

def priorRows (T₀ : N M → N M → Real M → Prop) (w t : N M) (Z : Real M) :=
  ∃ i, i < lo w ∧ T₀ (IU823FO.look w i) t Z

theorem priorRows_stage (d : Stages X T₀) : Stages X (priorRows T₀) := by
  constructor
  · rintro _ _ _ _ h ⟨i,p,r⟩
    exact ⟨i,p,d.localAt _ _ _ _ h r⟩
  · rintro _ _ _ g _ ⟨i,l,h⟩
    exact ⟨i,l,d.grow _ _ _ g _ h⟩
  unfold priorRows
  apply checkSome _ ident.left.left
  exact d.check (ident.left.left.look ident.right) ident.left.right.left ident.left.right.right

theorem priorRowsR (d : Stages X T₀) (w t : N M) : Region M (priorRows T₀ w t) :=
  fun a => CohenInternal.stageVarD (priorRows_stage d) (Num.const _) (Num.const _) a

def firstCap (T₀ : N M → N M → Real M → Prop) (w k b : N M) :=
  ∀ t, stretch (size (priorRows T₀ w t) t) k ≤ stretch b t

theorem firstCap_jump (d : Stages X T₀) :
    Check (bit (jump X)) (fun i => firstCap T₀ (lo i) (lo (hi i)) (hi (hi i))) := by
  let L i t := ¬stretch (size (priorRows T₀ (lo i) t) t) (lo (hi i)) ≤ stretch (hi (hi i)) t
  have s := priorRows_stage d
  have c : Computes (bit X) (fun i => size (priorRows T₀ (lo (lo i)) (hi i)) (hi i)) :=
    sizePC (P:=fun i => priorRows T₀ (lo (lo i)) (hi i)) ident.right (fun _ => s.localAt _ _)
      (s.check ident.left.left.left ident.left.right ident.right)
  have q : Check (bit X) (fun i => L (lo i) (hi i)) :=
    (Check.le (shiftPC c ident.left.right.left) (shiftPC ident.left.right.right ident.right)).neg
  apply (jump_query (P:=L) q).neg.congr
  intro i
  simp only [L,firstCap,not_exists,not_not]

theorem firstCap_of_cap (d : Stages X T₀) (q : Inside f) (u : bankSpec U T₀ f)
    (p : Cap U k n) (i : N M) : firstCap T₀ (IU823FO.tab i f) k n := by
  intro t
  have sub (Z : Real M) (r : priorRows T₀ (IU823FO.tab i f) t Z) : stage U 0 (plus t i) Z := by
    obtain ⟨j,l,v⟩ := r
    rw [lo_tab] at l
    rw [look_tab q l] at v
    exact (u _ _).mpr ⟨j,tll l (leQ _ _),d.grow _ _ _ (leP _ _) _ v⟩
  have a := size_mono (priorRowsR d _ _) (stageR U 0 (plus t i)) (plus t i) sub
  rw [size_scale (priorRowsR d _ _) ((priorRows_stage d).localAt _ _)] at a
  have b := ll (stretch_mono k a) (p (plus t i))
  rw [stretch_swap,stretch_assoc] at b
  exact cancel_stretch b

end Game

end Observation

end Directed
